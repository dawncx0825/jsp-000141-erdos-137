import UpChebMatch
import PriceBalance
import UpReady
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
include d hw ht P in
theorem matched (l : ℕ) (m : Mesh t) (hX : 9 ≤ X)
    (z : Fin 2 → 𝓞 E) {a : E} (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∀ i g, knots 1 t (V i g) ⊆ m.s) → (∀ i g, knots 1 t (U i g) ⊆ m.s) →
    principalRate hF m (r*q) X E = (n:ℝ)*(Trace.profile X).R := by
  intro C act n V U hV hU
  refine sync hF m (r*q) X hζ V U hV hU (fun g u hu => counted d w k t ht g hu)
    ?_ (roster_ready d w k hw t ht hX).2.1
  intro g j
  let s := fun i => spanLines r n (Fintype.card (C.J i))
  let L := splitCount (hu:=hu) P
  let o := position s k L
  let _ := reading o (pos_injective L) (n+1)
  let D := Sum.elim (bySlot hF m (r*q) X g j) (fun i => amounts m (U i) g j)
  obtain ⟨R,x,W,he,hw',hcut⟩ := paid_route (hu:=hu) d hw ht P l g
    (m.ge _ j.property) z ha hA
  have hh := exact_balance (fun i => amounts m (V i) g j) D
    (C:=obsMatrix (actions P l) R) (x:=x)
    (f:=fun b => (quoteFactor (hu:=hu) P l g (m.ge _ j.property) b)^2)
    (fun b hb => (hcut b hb).2)
  rw [Fintype.sum_sum_type] at hh
  exact hh

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.matched
