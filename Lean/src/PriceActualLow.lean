import PriceLedger
import PriceConsistent
import PriceNetProbe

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

omit [IsGalois ℚ E] in
private theorem change_decision {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {inst : DecidableEq β} {inst' : DecidableEq β}
    {v : FinPlace E} {V : α → Actual E} {r : ℕ} {X t : ℝ}
    {d : Price.Branch E r → β → ℕ} {z : α → 𝓞 E} {Y : γ → β → 𝓞 E} {a : α → γ}
    {Z : Price.Branch E r → β → β → 𝓞 E} {k : Price.Branch E r → β → 𝓞 E}
    {o : β → ℕ} {fee : Price.Branch E r → ℝ}
    (h : @Together _ _ _ _ _ _ _ _ _ _ inst _ _ v V r X t d z Y a Z k o fee L₀) :
    @Together _ _ _ _ _ _ _ _ _ _ inst' _ _ v V r X t d z Y a Z k o fee L₀ := by
  have h₁ : inst = inst' := Subsingleton.elim _ _
  subst inst
  exact h

set_option maxHeartbeats 650000 in
include d hw ht in
theorem actual_low (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (hc : ∀ i, ((c i:𝓞 E):E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = ((c i:𝓞 E):E) * rows P l i j) :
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

    let C₀ := scaledDetRate (hu:=hu) P l act V c w₀ D t t₀ +
       Price.clearCost w₀ D d₀ (fun j => rowDen (m:=m) (k:=k) (n:=n) (θ j).1 z)
    (∀ j, (∑ i, (marks w₀ D t t₀ (V i) j:ℝ)) = ∑ i, (d₀ j i:ℝ)) ∧
      Low (m:=m) (k:=k) (n:=n) w₀ V U D t t₀ M₀ (fun j => (θ j).1) z G e (fun i => o (part i)) C₀ L₀ := by
  intro C act n V U m L o θ M₀ d₀ C₀
  have h₁ := combined (hu:=hu) d hw ht P L₀ l ht₀ ht₁ z hz ha hA w₀ D (fun i => c i) G e hc hG
  have h₂ := ledger (hu:=hu) P l w₀ D ht₀ ht₁ V c d₀ (fun j => rowDen (m:=m) (k:=k) (n:=n) (θ j).1 z)
  refine ⟨consistent (hu:=hu) d hw ht P l ht₀ ht₁ z ha hA w₀ D,?_⟩
  exact low_of_together (m:=m) (k:=k) (n:=n) w₀ V U D t t₀ M₀ (fun j => (θ j).1) z G e (fun i => o (part i)) C₀
    (fun i => c i) (fun j => factorCharge (hu:=hu) P l w₀ j.2 ((w₀.resPrime.val:ℝ)^j.1.val/t₀))
    (change_decision L₀ h₁) h₂

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.actual_low
