import ScalarDet
import ScalarLift
import ScalarClip
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- A full monomial flag depends on the marked line alone. This also
handles intermediate orders tied at either endpoint of a clipped list. -/
namespace Erdos137.Scalar
open Matrix Submodule Module Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

def rowLevel (A : Matrix (Fin 2) (Fin 2) K) (q : Fin (n+1) → ℕ) (m : ℕ) :=
  span K (Set.range (fun i : {i // m ≤ q i} => rho n A i.val))

theorem row_adapted (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0)
    (q : Fin (n+1) → ℕ) : Adapted (rowLevel A q) q (rho n A) := by
  have h : LinearIndependent K (rho n A) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by rw [rho_det]; exact pow_ne_zero _ hA)
  intro m
  exact ⟨rfl, h.comp _ (Subtype.val_injective)⟩

theorem row_dimension (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0)
    (q : Fin (n+1) → ℕ) (m : ℕ) :
    finrank K (rowLevel A q m) = #{i | m ≤ q i} :=
  ((row_adapted A hA q).count m).symm

theorem row_antitone (A : Matrix (Fin 2) (Fin 2) K) (q : Fin (n+1) → ℕ) :
    Antitone (rowLevel A q) := by
  intro m l h
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨⟨i.val,h.trans i.property⟩,rfl⟩

theorem row_level_inclusion (T A : Matrix (Fin 2) (Fin 2) K) (hT : T 0 1 = 0)
    (q : Fin (n+1) → ℕ) (hq : Monotone q) (m : ℕ) :
    rowLevel (T*A) q m ≤ rowLevel A q m := by
  unfold rowLevel
  rw [rho_mul]
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he : (rho n T * rho n A) i.val =
      ∑ l : Fin (n+1), (rho n T i.val l) • rho n A l := by
    ext j
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (rho n T * rho n A) i.val ∈ rowLevel A q m
  rw [he]
  apply Submodule.sum_mem
  intro l _
  rcases lt_or_ge l i.val with h|h
  · have hz : rho n T i.val l = 0 := by
      change entry _ _ _ _ (T 0 1) _ _ = _
      rw [hT]
      exact entry_tri _ _ _ _ _ _ h
    rw [hz,zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (subset_span ⟨⟨l,i.property.trans (hq h)⟩,rfl⟩)

theorem same_mark (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (u : K) (hu : ∀ j, B 0 j = u*A 0 j)
    (q : Fin (n+1) → ℕ) (hq : Monotone q) (m : ℕ) :
    rowLevel B q m = rowLevel A q m := by
  have ha := isUnit_iff_ne_zero.mpr hA
  have hh : (B*A⁻¹) 0 1 = 0 := by
    calc
      _ = u*(A*A⁻¹) 0 1 := by
        simp only [Matrix.mul_apply,hu,mul_assoc,mul_sum]
      _ = 0 := by rw [Matrix.mul_nonsing_inv A ha]; simp
  have hl := row_level_inclusion (B*A⁻¹) A hh q hq m
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ ha] at hl
  exact Submodule.eq_of_le_of_finrank_eq hl ((row_dimension B hB q m).trans
    (row_dimension A hA q m).symm)

/-- Integral round, possibly halfway through its exchanges, at an
individual class. The degree is 2N and h ≤ k for the intermediate step. -/
def clipped (N t a h k : ℕ) (i : Fin (2*N+1)) : ℕ :=
  2*N*t + a * min (i.val-N) k - a * min (N-i.val) h

theorem clipped_monotone (N t a h k : ℕ) : Monotone (clipped N t a h k) := by
  intro i j hij
  have hi : i.val ≤ j.val := hij
  exact tsub_le_tsub
    (Nat.add_le_add_left (Nat.mul_le_mul_left a (min_le_min (by omega) le_rfl)) _)
    (Nat.mul_le_mul_left a (min_le_min (by omega) le_rfl))

theorem clipped_final (N t a : ℕ) (ha : a ≤ 2*t) (i : Fin (2*N+1)) :
    (clipped N t a N N i:ℝ) = order (2*N) t a i.val := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hcap : a*(N-i.val) ≤ 2*N*t := by
    calc
      _ ≤ (2*t)*N := Nat.mul_le_mul ha (Nat.sub_le ..)
      _ = 2*N*t := by ring
  rw [clipped,min_eq_left (show i.val-N ≤ N by omega),min_eq_left (Nat.sub_le N i.val),
    Nat.cast_sub (hcap.trans (Nat.le_add_right ..))]
  unfold order centered
  rcases le_total N i.val with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring

end
end Erdos137.Scalar
