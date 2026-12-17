import UpChebBranch
import UpChebAlignRate
import UpChebRouted
namespace Erdos137.Taps.Panel
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Erdos137.Shift
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open NumberField Finset Module Erdos137.Up Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



set_option maxHeartbeats 1800000 in
include d hw ht in
theorem execution (l : ℕ) (hX : 9 ≤ X)
    (z : Fin 2 → 𝓞 E) {a : E} (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let J := Inputs C r n k
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    ∀ (D : J → ℕ) (A' : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((D i:E)*rows P l i j)), (∀ i, D i ≠ 0) →

    ∀ (fee : J → ℝ) (leaves : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (T : Arrangement hζ V U fee leaves),
    (∀ Z' : Type, discount (t:=t) hζ Z' n X U = rate (Z:=Z') T.m
      (offset hF T.m (r*q) X E) (stair T.m X) (fun i => amounts T.m (U i)) F n) ∧
    routed hF T.m (r*q) X (graphRows (rows P l) D A' hi)
      (sequence (hu:=hu) P) (fun g j => graphOrder (fun i => T.orders i g j)) z
      (fun i => amounts T.m (U i)) := by
  intro C act n J V U D A' hi hz fee leaves T
  constructor
  · intro Z'
    exact discount_rate hF T.m (r*q) X hζ U Z' T.exit
      (fun i g v hv => (counted d w k t ht g hv i).2)
      (matched (hu:=hu) d hw ht P l T.m hX z ha hA T.entry T.exit)
  intro g j
  have he : (fun i => T.orders i g j) = (fun i => amounts T.m (V i) g j) := by
    funext i
    apply Nat.cast_injective (R:=ℝ)
    rw [counts T.m (V i) g (fun u hu => (counted d w k t ht g hu i).1)]
    exact T.orders_spec i g j (T.m.band j).lo_mem
  dsimp only
  rw [he]
  exact paid_rows (hu:=hu) d hw ht P l T.m z ha hA D A' hi hz g j

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.execution
