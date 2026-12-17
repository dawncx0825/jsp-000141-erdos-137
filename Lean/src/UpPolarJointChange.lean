import UpPolarJointRealize

namespace Erdos137.Calibration.RowProgram
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

variable {K X Y : Type} [Field K] [NumberField K] [Fintype X] [Nonempty X] {A : Env X}
    [Fintype Y] [Nonempty Y] {B : Env Y} {n b : ℕ}
    {P : Type} [Fintype P] [DecidableEq P] (p : P) (t : Fin (n+n))
variable (R : RowProgram K A B n (Fin b × OtherWords (m:=(fun _ : P => n+n)) p t)) (S : Test K A) (T : Test K B)
    (M M₀ : P → Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 K))
    (c : Fin b → Cut)
    (D : ℝ) (step : P → Fin (n+n) → ℝ)
    (hc : R.c = fun a => c a.1)
    (hd : R.d = fun a => laneBase (m:=(fun _ : P => n+n)) p t D step a.2)

variable [IsGalois ℚ K] [Profiles] [NeZero n]
  {α β : Type}
  (L : Ledger K P α β (fun _ => n+n)) (N : ℕ)
  (r : (K →+* ℂ) → ℝ) (U : (K →+* ℂ) → P → Fin (n+n) → ℝ)
  (W : WindowPrice.System K)

local notation "wd" => (fun _ : P => n+n)

include hc hd in
theorem paired_change (hm : M p = dual R.Q R.M) (h₀ : M₀ p = 1)
    (hu : ∀ q, IsUnit (M₀ q)) (hu' : ∀ q, IsUnit (M q))
    (he : ∀ q, q ≠ p → M q = M₀ q) (hz : ∀ i, step p i = 0)
    (hr : ∀ σ, 0 < r σ) (hs : ∀ σ i a, 0 < U σ i a)
    (hq : ∀ u ∈ L.U, ∀ a ∈ L.slots u, ∀ l, L.q u a l ≤ N)
    {ω : ℝ} (hb : 0 < b) (hw : 0 < ω) :
    ∀ (F : Fin b → ((P → Fin (n+n)) → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K))
      (hF : ∀ u j, (A.prod B).Typed (c u).J (datum (m:=wd) (F u) j)),
    (∀ u g, primingForm (m:=wd) p t M (F u) g = R.jointMap (u,g)) →
    ∀ (S : Test K A) (T : Test K B) (k : ℕ) (base : ℝ),
      let d := priorDepth (m:=wd) D step
      let h := opposite (fun l : Fin n => R.r (l.val+1)) (R.r 0)
      let d' := fun w : P → Fin (n+n) => d w + h (w p)
      let scale := (b:ℝ)*ω*Fintype.card (OtherWords (m:=wd) p t)
      let cost M' := measured (m:=wd) M' c F hF (pairedTest S T) W ω base
      let rates M' := expected (m:=wd) M' L N r U k
      let B₀ := offsetPrice (m:=wd) M L N r U p k
      W.C.cost (R.padded S T) / scale - W.C.cost (R.jointBase S T) / scale -
        mainBill h (rowRate (dual R.Q R.M) (fun σ => U σ p) B₀) (localJet (m:=wd) M L N p) =
      ((n+n:ℕ):ℝ) * ((cost M d' - cost M₀ d) - (price (rates M) d' - price (rates M₀) d)) := by
  intro F hF hf S T k base
  have eq₁ := padded_lane p t R S T M c F hF D step hc hd (fun a => hf a.1 a.2) hm
  have eq₂ := jointBase_lane p t R S T M M₀ c F hF D step hc hd (fun a => hf a.1 a.2) h₀ he
  have h := lane_discrepancy (m:=wd) p t M c F hF (pairedTest S T) W D step L N r U hb hw
    base hz (opposite (fun l : Fin n => R.r (l.val+1)) (R.r 0)) k M₀ hu' hu hr hs hq he
  dsimp only at h ⊢
  rw [eq₁,eq₂] at h
  rw [← hm]
  exact h

end
end Erdos137.Calibration.RowProgram
#print axioms Erdos137.Calibration.RowProgram.paired_change
