import ContactIntegral

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology
noncomputable section

/-- A logarithmic scale realized by a single multiplier, simultaneously
for all Frobenius shifts. Uses the rational-root argument of OAI's Gauss.Box. -/
theorem scale_dense (p : Nat.Primes) (x ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ, x < w ∧ w < x+ε ∧ ∃ χ : ℂ_[p], ‖χ‖ = exp (-w) := by
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt_one (ℂ_[p])
  have hL := neg_pos.mpr (log_neg ha ha')
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_lt_div_of_pos_right
    (lt_add_of_pos_right x hε) hL)
  refine ⟨q * -log ‖a‖,(div_lt_iff₀ hL).mp hq,(lt_div_iff₀ hL).mp hq',?_⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  have hn : z ≠ 0 := by
    rintro rfl
    rw [← hz,zero_pow q.den_ne_zero,norm_zero] at ha
    exact ha.false
  refine ⟨z ^ q.num,?_⟩
  rw [← log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (norm_pos_iff.mpr (zpow_ne_zero _ hn)))
    (Set.mem_Ioi.mpr (exp_pos _)),log_exp,← hz,norm_zpow,log_zpow,norm_pow,log_pow,
    Rat.cast_def]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)

attribute [local fun_prop] firstValue_cont secondValue_cont

theorem band_cont (n m : ℕ) (t : ℝ) : Continuous (bandCharge S n m t) := by
  unfold bandCharge
  dsimp only [mixedRate,Set.indicator,firstRate,bothRate]
  split_ifs <;> fun_prop

def Selected.rate (n : ℕ) (t w : ℝ) := ∑ m ∈ range 4, bandCharge S n m t w

theorem Selected.nearby (n : ℕ) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ w : ℝ, f.w/t < w ∧ w < f.w/t + ε ∧ S.rate n t (f.w/t) - ε ≤ S.rate n t w ∧
      ∃ χ : ℂ_[v.resPrime], Nonempty (∀ m, Wave S χ w m) ∧ ‖χ‖ = exp (-w) := by
  have hc : Continuous (S.rate n t) := continuous_finsetSum _ fun m _ => band_cont S n m t
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=f.w/t)) ε hε
  obtain ⟨w,hw,hw',χ,hχ⟩ := scale_dense v.resPrime (f.w/t) _ (lt_min hδ hε)
  have hh := h (x:=w) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hw)]
                          linarith [min_le_left δ ε])
  rw [Real.dist_eq,abs_lt] at hh
  refine ⟨w,hw,by linarith [min_le_right δ ε],by linarith,χ,?_,hχ⟩
  exact ⟨fun m => Classical.choice (shared_exists S χ w
    ((div_nonneg f.w_nonneg ht.le).trans hw.le) hχ m)⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.nearby
