import UpPlacePrice
import UpMoments
import UpSheetBudget

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsTotallyReal F] [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

variable (ho : M%2=1)

include d ht hw ho in
theorem sheet_arch (hx : 1 ≤ X) (m : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let S := sheet hζ hm hf C (fun i => i.val) act Q r n w k t m
    (∑ i, (S.p i).A) - (∑ j, (S.f j).A) =
      physicalPrice hζ hm hf hF Y A hd Q r q w k t := by
  intro C act n S
  let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
  let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
  refine (aggregate_arch t V U).trans ?_
  simp only [physicalPrice,average]
  rw [← add_div,← sum_add_distrib]
  refine congrArg (fun x : ℝ => x / finrank ℚ E) (sum_congr rfl fun v _ => ?_)
  rw [← mul_add]
  exact congrArg ((v.mult:ℝ)* ·) (place_price d w k hw t ht ho v.embedding hx)

include d ht hw ho in
theorem sheet_error (hx : 1 ≤ X) (m : ℕ)
    (D M₀ Λ target frame leading slack rem : ℝ)
    (hp : let C := family hζ hm hf hF Y A hd
          let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
          let n := 2*(r*q)
          let S := sheet hζ hm hf C (fun i => i.val) act Q r n w k t m
          physicalPrice hζ hm hf hF Y A hd Q r q w k t +
            S.net M₀ D + Real.log Λ*S.ranks ≤ target + slack)
    (he : frame ≤ leading + rem) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let S := sheet hζ hm hf C (fun i => i.val) act Q r n w k t m
    errors M₀ D S.p S.f S.leaf target (frame + Real.log Λ * S.ranks) leading ≤ slack + rem := by
  intro C act n S
  apply S.error_le M₀ D (physicalPrice hζ hm hf hF Y A hd Q r q w k t + rem)
  · dsimp only at hp
    linarith only [hp]
  have h : (∑ i, (S.p i).A) - (∑ j, (S.f j).A) =
      physicalPrice hζ hm hf hF Y A hd Q r q w k t := sheet_arch d w k hw t ht ho hx m
  linarith only [h,he]

end
end Erdos137.Up
#print axioms Erdos137.Up.sheet_arch
#print axioms Erdos137.Up.sheet_error
