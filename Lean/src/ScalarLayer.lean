import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/- Integral monomial matrices and the active minor at offset h in S §9.1.
Only the degree i in the first variable needs to be recorded. -/
namespace Erdos137.Scalar
open Polynomial Matrix Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K]

def entry (n i l : ℕ) (a b c d : R) : R :=
  ((C a*X+C b)^i * (C c*X+C d)^(n-i)).coeff l

theorem coeff_power_dvd {ξ a b : R} (hb : ξ ∣ b) (f : R[X]) (i l : ℕ) :
    ξ^(i-l) ∣ ((C a*X+C b)^i * f).coeff l := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
    cases l with
    | zero =>
      simp only [Nat.sub_zero,coeff_X_mul_zero,mul_zero,zero_add,pow_succ']
      exact mul_dvd_mul hb (ih 0)
    | succ l =>
      rw [coeff_X_mul,Nat.succ_sub_succ_eq_sub]
      refine dvd_add (dvd_mul_of_dvd_right (ih l) a) ?_
      exact (pow_dvd_pow ξ (by omega : i-l ≤ (i-(l+1))+1)).trans
        (by rw [pow_succ']; exact mul_dvd_mul hb (ih (l+1)))

theorem entry_dvd (n i l : ℕ) {ξ a b c d : R} (hb : ξ ∣ b) :
    ξ^(i-l) ∣ entry n i l a b c d :=
  coeff_power_dvd hb _ i l

theorem vanished_column (n i l h : ℕ) {ξ a b c d : R} (hb : ξ ∣ b)
    (hl : l ≤ h) (hi : h < i) :
    ξ^(h+1) ∣ entry n i l a b c d * ξ^(min h l) := by
  rw [min_eq_right hl]
  apply (pow_dvd_pow ξ (by omega : h+1 ≤ i-l+l)).trans
  rw [pow_add]
  exact mul_dvd_mul (entry_dvd n i l hb) dvd_rfl

theorem entry_map (n i l : ℕ) (a b c d : R) (θ : R →+* K) :
    θ (entry n i l a b c d) = entry n i l (θ a) (θ b) (θ c) (θ d) := by
  unfold entry
  rw [← coeff_map]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_C,map_X]

theorem entry_tri (n i l : ℕ) (a c d : R) (hl : l < i) :
    entry n i l a 0 c d = 0 := by
  simp only [entry,map_zero,add_zero,mul_pow,← map_pow,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_right (not_le.mpr hl),mul_zero]

theorem entry_diag (n i : ℕ) (a c d : R) :
    entry n i i a 0 c d = a^i*d^(n-i) := by
  simp only [entry,map_zero,add_zero,mul_pow,← map_pow,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero]
  simp

abbrev Active (n h : ℕ) := {i : Fin (n+1) // h < i.val}

def layer (n h : ℕ) (a c d : R) : Matrix (Active n h) (Active n h) R :=
  Matrix.of fun i l => entry n i.val.val l.val.val a 0 c d

theorem layer_det (n h : ℕ) (a c d : R) :
    (layer n h a c d).det = ∏ i : Active n h, a^i.val.val * d^(n-i.val.val) := by
  have ht : (layer n h a c d).IsUpperTriangular := by
    intro i l hl
    exact entry_tri _ _ _ _ _ _ hl
  rw [Matrix.det_of_isUpperTriangular ht]
  exact prod_congr rfl fun i _ => entry_diag _ _ _ _ _

theorem layer_injective [NoZeroDivisors R] (n h : ℕ) {a c d : R} (ha : a ≠ 0) (hd : d ≠ 0) :
    Function.Injective (layer n h a c d).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [layer_det]
  let : Nontrivial R := ⟨a,0,ha⟩
  exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)

theorem layer_kernel [NoZeroDivisors K] (n h : ℕ) {a c d ξ : R}
    (θ : R →+* K) (hker : ∀ x, θ x = 0 ↔ ξ ∣ x) (ha : θ a ≠ 0) (hd : θ d ≠ 0)
    (u : Fin (n+1) → R) :
    (layer n h (θ a) (θ c) (θ d)) *ᵥ (fun i => θ (u i.val)) = 0 ↔
      ∀ i : Fin (n+1), h < i.val → ξ ∣ u i := by
  constructor
  · intro he i hi
    have hz := layer_injective (c:=θ c) n h ha hd (he.trans (mulVec_zero _).symm)
    exact (hker _).mp (congrFun hz ⟨i,hi⟩)
  · intro hu
    have he : (fun i : Active n h => θ (u i.val)) = 0 :=
      funext fun i => (hker _).mpr (hu _ i.property)
    rw [he,mulVec_zero]

end
end Erdos137.Scalar
