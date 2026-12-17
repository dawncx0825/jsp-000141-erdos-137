import UpChebMatched
import UpTapReceive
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
theorem paid_rows (l : ℕ) (m : Mesh t)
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
    ∀ g j, receivesRows (graphRows (rows P l) D A' hi) (sequence (hu:=hu) P)
      (graphOrder (fun i => amounts m (V i) g j)) ((baseEquiv hF).symm g).1 z
      (bySlot hF m (r*q) X g j) (fun i => amounts m (U i) g j) := by
  intro C act n J V U D A' hi hz g j
  let s := fun i => spanLines r n (Fintype.card (C.J i))
  let L := splitCount (hu:=hu) P
  let o := position s k L
  let _ := reading o (pos_injective L) (n+1)
  obtain ⟨R,x,W,he,hw',hcut⟩ := paid_route (hu:=hu) d hw ht P l g
    (m.ge _ j.property) z ha hA
  have H := paid_receives ((baseEquiv hF).symm g).1 z (rows P l) D A' hi hz o
    (fun i => amounts m (V i) g j) _ _ x W he hw'
  suffices h : ∀ b, 0 < Sum.elim (bySlot hF m (r*q) X g j) (fun i => amounts m (U i) g j) b → ∀ i, amounts m (V i) g j < Sum.elim (bySlot hF m (r*q) X g j) (fun a => amounts m (U a) g j) b → x b i = 0 by
    convert H h using 1 <;> first | rfl | apply Subsingleton.elim
  intro b hb
  exact (hcut _ hb).2.1.1 ⟨b,le_rfl⟩

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.paid_rows
