import ScalarFrameScaledGS

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {K I J Y : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

def byRow : Matrix (FeeIndex I n J) (I ⊕ Coordinates n J) (𝓞 K) :=
  (pureMatrix M).submatrix (arrange (pureKey I n o)) id

omit [NumberField K] in
theorem byRow_unit :
    ((byRow M o).submatrix id (arrange (pureKey I n o))).det ≠ 0 := by
  change ((pureMatrix M).submatrix (arrange (pureKey I n o)) (arrange (pureKey I n o))).det ≠ 0
  rw [det_submatrix_equiv_self,pure_det]
  exact one_ne_zero

def signal (j : I ⊕ Coordinates n J) : Y → 𝓞 K := Φ (Pi.single j 1)

omit [NumberField K] in
theorem serial_expansion (i : FeeIndex I n J) (x : Y) :
    serial M o Φ i x = (byRow M o *ᵥ fun j => signal Φ j x) i := by
  let r := byRow M o i
  have he : r = ∑ j, r j • (Pi.single j (1:𝓞 K) : I ⊕ Coordinates n J → 𝓞 K) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    simp
  change Φ r x = _
  rw [he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul]; rfl

end
end Erdos137.Scalar.Frame.Polar
