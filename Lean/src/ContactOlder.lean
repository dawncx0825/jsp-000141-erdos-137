import ContactPast

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar Mixed
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}

def earlierWeight (Q : Prism p E) (φ : F →+* ℂ_[p]) (m i : ℕ) :=
  ∑ σ : Branch E φ, ∑ τ : Branch E φ, Q.w (m,σ.val) (Q.eta (i,τ.val))

def older (Q : Prism p E) (φ : F →+* ℂ_[p]) (m : ℕ) (t : ℝ) :=
  ∑ i ∈ range m, earlierWeight Q φ m i * Mixed.profile (t/(p.val:ℝ)^i)

theorem Past.normal (W : Past Q φ m) (t : ℝ)
    (hk : ∀ i < m, (W.k i : ℝ) = Mixed.profile (t/(p.val:ℝ)^i)) :
    (∑ σ, W.cost σ) / (p.val:ℝ)^m = older Q φ m t := by
  unfold cost older
  rw [sum_comm,sum_div,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [earlierWeight,sum_mul,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_mul,sum_div]
  refine sum_congr rfl fun τ _ => ?_
  rw [hk i.val i.isLt,price,Prism.w]
  dsimp only
  ring

theorem past_integral (Q : Prism p E) (φ : F →+* ℂ_[p]) :
    ∑ m ∈ range 4, (∫ t in (1/(p.val:ℝ))..1,
      Mixed.profile (t/(p.val:ℝ)^m) * older Q φ m t) = crossIntegral Q φ := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  unfold crossIntegral
  rw [sum_comm (s:=range 3)]
  refine sum_congr rfl fun m hm => ?_
  have hm3 : m ≤ 3 := by rw [mem_range] at hm; omega
  let D (j : ℕ) (t : ℝ) := earlierWeight Q φ m (m-(j+1)) *
    (Mixed.profile (t/(p.val:ℝ)^m) * Mixed.profile ((p.val:ℝ)^(j+1)*(t/(p.val:ℝ)^m)))
  have he : (fun t => Mixed.profile (t/(p.val:ℝ)^m) * older Q φ m t) =
      fun t => ∑ j ∈ range m, D j t := by
    ext t
    unfold older
    rw [← sum_range_reflect,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j+1 ≤ m := mem_range.mp hj
    have hz : t/(p.val:ℝ)^(m-(j+1)) = (p.val:ℝ)^(j+1)*(t/(p.val:ℝ)^m) := by
      rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_comm ((p.val:ℝ)^(j+1)),mul_assoc,← pow_add,Nat.add_sub_of_le hj']
    unfold D
    rw [show m-1-j=m-(j+1) by omega,hz,mul_left_comm]
  have hint (j : ℕ) (_ : j ∈ range m) : IntervalIntegrable (D j) MeasureTheory.volume
      (1/(p.val:ℝ)) 1 := by
    exact (((overlap_integrable (pow_pos hp (j+1))).comp_div
      (pow_pos hp m).ne').const_mul (earlierWeight Q φ m (m-(j+1)))).intervalIntegrable
  rw [he,intervalIntegral.integral_finsetSum hint]
  erw [← sum_subset (range_mono hm3) (f:=fun j =>
    (if j+1 ≤ m then earlierWeight Q φ m (m-(j+1)) else 0) * slotProduct p.val m (j+1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [if_pos (show j+1 ≤ m from mem_range.mp hj)]
    exact intervalIntegral.integral_const_mul _ _
  · intro j _ hj
    rw [if_neg (show ¬j+1 ≤ m from fun h => hj (mem_range.mpr h)),zero_mul]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Past.normal
#print axioms Erdos137.Relative.past_integral
