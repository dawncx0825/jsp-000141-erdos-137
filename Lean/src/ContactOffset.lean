import ContactPrior

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

section rows
open Polynomial Matrix
variable {R K : Type*} [CommRing R] [Field K]

theorem entry_div (n i l : ℕ) (a b c d u : K) :
    entry n i l a b (c/u) (d/u) = entry n i l a b c d / u^(n-i) := by
  have he : C (c/u)*X+C (d/u) = C u⁻¹*(C c*X+C d) := by
    rw [div_eq_inv_mul,div_eq_inv_mul,map_mul,map_mul,mul_add,mul_assoc]
  rw [entry,entry,he,mul_pow,mul_left_comm,← map_pow,coeff_C_mul,inv_pow,div_eq_inv_mul]

/-- The normalized graded row, with all previously active columns retained.
The single factor u is evaluated before division, so it need not be a unit in R. -/
theorem graded_row (n h : ℕ) {a b c d ξ : R} (θ : R →+* K) (u : K)
    (hker : ∀ x, θ x = 0 ↔ ξ ∣ x) (hb : ξ ∣ b) (z : Fin (n+1) → R)
    (i : Active n h) :
    ∃ r, total n a b c d (shifted n h ξ z) i.val.val = ξ^h*r ∧
      θ r / u^(n-i.val.val) =
        ((layer n h (θ a) (θ c/u) (θ d/u)) *ᵥ (fun l => θ (z l.val))) i := by
  let f := fun l : Fin (n+1) => entry n i.val.val l.val a b c d * shifted n h ξ z l
  let q := ∑ l : Active n h, entry n i.val.val l.val a b c d * z l.val
  have hv : ξ^(h+1) ∣ ∑ l : {l : Fin (n+1) // ¬h < l.val}, f l.val := by
    apply dvd_sum
    intro l _
    unfold f shifted
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (vanished_column n _ _ h hb (not_lt.mp l.property) i.property) _
  have he : (∑ l : Active n h, f l.val) = ξ^h*q := by
    unfold q
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold f shifted
    rw [min_eq_left l.property.le,mul_left_comm]
  obtain ⟨w,hw⟩ := hv
  refine ⟨q+ξ*w,?_,?_⟩
  · change ∑ l, f l = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin (n+1) => h < l.val) f,he,hw,
      pow_succ,mul_add,mul_assoc]
  · rw [map_add,(hker _).mpr (dvd_mul_right ξ w),add_zero]
    unfold q
    rw [map_sum,sum_div,mulVec,dotProduct]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul,entry_map,(hker _).mpr hb,layer,of_apply,entry_div]
    ring

end rows
end
end Erdos137.Relative
#print axioms Erdos137.Relative.graded_row
