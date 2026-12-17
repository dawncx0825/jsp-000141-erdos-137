import UpPolarMatch
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
open Finset Submodule Module NumberField
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (A M : Matrix (Fin n) (Fin n) (𝓞 K))
open Matrix

theorem matrix_chart (hd : A.det ≠ 0) :
    ∃ T : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ i,
      T (Pi.single i (1:K)) = liftRows (algebraMap (𝓞 K) K) (A i) := by
  let f := algebraMap (𝓞 K) K
  have hu : IsUnit (f.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (fun hx => hd (RingOfIntegers.ext hx))
  let B := fun i => liftRows f (A i)
  have hb : LinearIndependent K B := Matrix.linearIndependent_rows_of_isUnit hu
  have hc : Fintype.card (Fin n) = finrank K (Fin n → K) :=
    (Module.finrank_fintype_fun_eq_card K).symm
  let U := basisOfLinearIndependentOfCardEqFinrank' B hb hc
  refine ⟨U.equivFun.symm,fun i => ?_⟩
  rw [Basis.equivFun_symm_apply,sum_eq_single i]
  · simp [U,B,f]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  simp

theorem flag_rank (hd : A.det ≠ 0) (k : ℕ) :
    finrank K (fieldSpan (initial A k)) = finrank K (headSpace K n k) := by
  obtain ⟨T,hT⟩ := matrix_chart A hd
  rw [← image_head T A hT]
  exact ((headSpace K n k).equivMapOfInjective T.toLinearMap T.injective).finrank_eq.symm

theorem triangular_flag (hl : A.IsLowerTriangular) (ha : A.det ≠ 0)
    (hm : M.det ≠ 0) (k : ℕ) :
    fieldSpan (initial (A*M) k) = fieldSpan (initial M k) := by
  apply Submodule.eq_of_le_of_finrank_le
  · refine span_le.mpr ?_
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    let f := algebraMap (𝓞 K) K
    have he : liftRows f ((A*M) i) = ∑ j, f (A i j) • liftRows f (M j) := by
      funext l
      simp [liftRows,Matrix.mul_apply]
    rw [he]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge i j with h|h
    · simp [hl h]
    exact Submodule.smul_mem _ _ (subset_span ⟨_,⟨j,lt_of_le_of_lt (show j.val ≤ i.val from h) (show i.val < k from hi),rfl⟩,rfl⟩)
  rw [flag_rank _ hm,flag_rank _ (show (A*M).det ≠ 0 by rw [det_mul]; exact mul_ne_zero ha hm)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.triangular_flag
