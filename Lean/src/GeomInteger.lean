import GeomScale
import Mathlib.NumberTheory.Height.NumberField

namespace Erdos137.Relative
open NumberField Real Finset Filter Topology
open scoped Classical
noncomputable section

variable {E M I : Type} [Field E] [NumberField E] [Fintype M] [Fintype I]

theorem clear_row (v : M → E) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, IsIntegral ℤ ((d:E)*v j) := by
  have h (j : M) : ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d:E)*v j) := by
    obtain ⟨d,hd,a,ha,_⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (v j)
    exact ⟨d,hd,ha.symm ▸ a.property⟩
  choose d hd hi using h
  refine ⟨∏ j, d j, prod_pos (fun j _ => Nat.pos_of_ne_zero (hd j)),?_⟩
  intro j
  obtain ⟨m,hm⟩ := dvd_prod_of_mem d (mem_univ j)
  rw [hm,Nat.cast_mul,mul_comm (d j:E),mul_assoc]
  exact (isIntegral_natCast (R:=ℤ) (B:=E) m).mul (hi j)

/-- H = log k. A single integer has the same image at every embedding.
D is a positive denominator for one packet row; x = B_i/e - log Λ. -/
def integerScale (D : ℕ) (x : ℝ) (k : ℕ) := D*⌊(exp x/D)*k⌋₊

theorem integer_ratio {D : ℕ} (hD : 0 < D) (x : ℝ) :
    Tendsto (fun k : ℕ => (integerScale D x k:ℝ)/k) atTop (𝓝 (exp x)) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have h := ((tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ exp x / D)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (D:ℝ)
  rw [mul_div_cancel₀ _ hD'.ne'] at h
  simpa only [integerScale,Nat.cast_mul,mul_div_assoc,Function.comp_def] using h

theorem integer_pos {D : ℕ} (hD : 0 < D) (x : ℝ) :
    ∀ᶠ k in atTop, 0 < integerScale D x k := by
  filter_upwards [(integer_ratio hD x).eventually (lt_mem_nhds (exp_pos x))] with k hk
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hk

theorem integer_log {D : ℕ} (hD : 0 < D) (x : ℝ) :
    Tendsto (fun k => log (integerScale D x k) - log (k:ℝ)) atTop (𝓝 x) := by
  have h := (integer_ratio hD x).log (exp_pos x).ne'
  rw [log_exp] at h
  apply h.congr'
  filter_upwards [integer_pos hD x,eventually_gt_atTop 0] with k hk hk'
  exact log_div (by positivity) (by positivity)

theorem integer_rows (rows : I → M → E) (x : I → ℝ) :
    ∃ a : ℕ → I → ℕ,
      (∀ k i j, IsIntegral ℤ ((a k i:E)*rows i j)) ∧
      (∀ᶠ k in atTop, ∀ i, 0 < a k i) ∧
      (∀ i, Tendsto (fun k => (a k i:ℝ)/k) atTop (𝓝 (exp (x i)))) ∧
      (∀ i, Tendsto (fun k => log (a k i:ℝ)-log (k:ℝ)) atTop (𝓝 (x i))) := by
  choose D hD hi using fun i => clear_row (rows i)
  refine ⟨fun k i => integerScale (D i) (x i) k,?_,eventually_all.mpr (fun i =>
    integer_pos (hD i) _),fun i => integer_ratio (hD i) _,fun i => integer_log (hD i) _⟩
  intro k i j
  dsimp only
  rw [integerScale,Nat.cast_mul,mul_comm (D i:E),mul_assoc]
  exact (isIntegral_natCast (R:=ℤ) (B:=E) _).mul (hi i j)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.integer_rows
