import PricePaidRoad
import PriceDetPull
import PriceFactorTail
import PriceByLayer

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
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



variable {ι : Type} {μ : Ultrafilter ι} (L₀ : Series μ)
  {γ : Type} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1600000 in
include d hw ht in
theorem applied (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (b : ℕ)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → 𝓞 E)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (hc : ∀ i, (c i:E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = (c i:E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L
    let θ := (baseEquiv hF).symm σ
    let M₀ := selectedOrder (r*q) X θ.2 hv
    let d₀ := Sum.elim M₀ (fun j => cutVal t σ v (U j))
    ByLayer (b,slotMap w₀ σ) (fun i => cutVal t σ v (V i)) d₀ c G e
      (paidRow θ.1 z d₀) (rowDen θ.1 z) (fun j => o (part j))
      (factorCharge (hu:=hu) P l w₀ σ v) L₀ := by
  intro C act n V U m L o θ M₀ d₀
  let _ := reading o (pos_injective L) (n+1)
  obtain ⟨R,x,W,he,hw',hcut⟩ := paid_route (hu:=hu) d hw ht P l σ hv z ha hA
  refine by_layer (b,slotMap w₀ σ) (fun i => cutVal t σ v (V i)) d₀ c G e
    (paidRow θ.1 z d₀) (rowDen θ.1 z) (fun j => o (part j))
    (factorCharge (hu:=hu) P l w₀ σ v) Z (rows P l) W (rowDen_ne θ.1 z hz)
    (quoteFactor (hu:=hu) P l σ hv) (fun j hj => (hcut j hj).1)
    (fun j hj => (hcut j hj).2) hc hG he hw' ?_
  intro N hN
  rw [factorCharge,dite_eq_left hv]
  exact quote_sum_extend (hu:=hu) P l σ hv w₀ hN

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.applied
