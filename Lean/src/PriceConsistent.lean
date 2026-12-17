import PriceCombined
import PriceBalance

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
theorem consistent (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L

    let θ (j : Price.Branch E D) := (baseEquiv hF).symm j.2
    let M₀ (j : Price.Branch E D) :=
      selectedOrder (r*q) X (θ j).2 (level_ge w₀ ht₀ ht₁ j.1.val)
    let d₀ (j : Price.Branch E D) := Sum.elim (M₀ j) (fun i => marks w₀ D t t₀ (U i) j)
    ∀ c, (∑ i, (marks w₀ D t t₀ (V i) c:ℝ)) = ∑ i, (d₀ c i:ℝ) := by
  intro C act n V U m L o θ M₀ d₀ c
  let _ := reading o (pos_injective L) (n+1)
  obtain ⟨R,x,W,he,hw',hcut⟩ := paid_route (hu:=hu) d hw ht P l c.2
    (level_ge w₀ ht₀ ht₁ c.1.val) z ha hA
  exact exact_balance (fun i => marks w₀ D t t₀ (V i) c) (d₀ c)
    (C:=obsMatrix (actions P l) R) (x:=x)
    (f:=fun b => (quoteFactor (hu:=hu) P l c.2 (level_ge w₀ ht₀ ht₁ c.1.val) b)^2)
    (fun b hb => (hcut b hb).2)
end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.consistent
