import UpPolarJointChange
import UpTensorJetPositive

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
theorem paired_loss (hm : M p = dual R.Q R.M) (h₀ : M₀ p = 1)
    (hu : ∀ q, IsUnit (M₀ q)) (hu' : ∀ q, IsUnit (M q))
    (he : ∀ q, q ≠ p → M q = M₀ q) (hz : ∀ i, step p i = 0)
    (hr : ∀ σ, 0 < r σ) (hs : ∀ σ i a, 0 < U σ i a)
    (hq : ∀ u ∈ L.U, ∀ a ∈ L.slots u, ∀ l, L.q u a l ≤ N)
    (V : (K →+* ℂ) → Fin n → ℝ) (hV : ∀ σ, U σ p = doubled (V σ))
    (Q : Fin n → ℕ) {δ top : ℝ} (hδ : 0 ≤ δ)
    (hγ : ∀ σ i, Real.log (lengthRow (stdFrame (dual R.Q R.M) σ (doubled (V σ))) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame R.M σ (V σ)) i) + Real.log (Q i) + δ)
    (hdp : ∀ i, DepthRange (R.d i) top R.r)
    (hbox : ∀ j : Fin n, R.r (j.val+1) ∈ Set.Icc 0 (R.r 0))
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
      W.C.cost (R.reverse S T) / scale -
        (W.C.cost (R.leftBase S) / scale + W.C.cost (R.yTest T 0) / scale) -
        rearBill (R.r 0) (fun l : Fin n => R.r (l.val+1)) (rowRate R.M V B₀)
          (fun i => Module.finrank ℚ K * Real.log (Q i)) ≤
      ((n+n:ℕ):ℝ) * ((cost M d' - cost M₀ d) - (price (rates M) d' - price (rates M₀) d)) +
        n*(R.r 0*(Module.finrank ℚ K*δ)) := by
  intro F hF hf
  have hchange := paired_change p t R M M₀ c D step hc hd L N r U W
    hm h₀ hu hu' he hz hr hs hq hb hw F hF hf
  intro S T k base
  have hγ₀ : Nonempty (OtherWords (m:=wd) p t) := ⟨⟨fun _ => t,rfl⟩⟩
  have ha : 0 < (b:ℝ)*ω*Fintype.card (OtherWords (m:=wd) p t) := by positivity
  have hb' := dual_bill R.M R.Q V Q (offsetPrice (m:=wd) M L N r U p k)
    (fun l : Fin n => R.r (l.val+1)) hbox hδ hγ (localJet (m:=wd) M L N p)
    (localJet_nonneg (m:=wd) M L N p)
  have heq := hchange S T k base
  dsimp only at heq ⊢
  rw [← heq,show (fun σ => U σ p) = fun σ => doubled (V σ) from funext hV]
  exact R.rear_loss_joint S T W ha hdp _ _ _ _ _ _ _ hb'

end
end Erdos137.Calibration.RowProgram
#print axioms Erdos137.Calibration.RowProgram.paired_loss
