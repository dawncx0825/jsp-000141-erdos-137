import UpLocalTests
import UpSheet
import TraceProfile

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000


include d ht hw in
theorem roster_ready (hX : 9 ≤ X) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let L := share hζ hm hf C (fun i => i.val) act Q r n w k t (smallLeaves (Bool × Cell X) Z)
    (∀ v : FinPlace E, Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U t v (levelsFor X t v.resPrime)) (excessAt hζ V U t v)) ∧
    ((∑ i, (packet hζ 1 t (V i)).R) =
      (finrank ℚ E:ℝ)*(n+1)*n*(Trace.profile X).R + ∑ i, (packet hζ 1 t (U i)).R) ∧
    Nonempty (∀ i, LeafData hζ t X Z (V i) (L i)) := by
  intro C act n V U L
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hi (i) : Function.Injective (act i) := fun _ _ h => Subtype.ext ((baseEquiv hF).injective h)
  refine ⟨fun v => roster_excess d w k t ht hx v (levelsFor_rows X t v.resPrime),?_,
    ⟨fun i => Classical.choice (leaf_data hζ hm hf C (fun i => i.val) act Q r n w k t hi
      (hx.trans ht) i)⟩⟩
  rw [← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat]
  exact (sheet_moments d w k hw t ht hX (smallLeaves (Bool × Cell X) Z)).1

end
end Erdos137.Up
#print axioms Erdos137.Up.roster_ready
