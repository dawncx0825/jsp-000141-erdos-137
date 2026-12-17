import PriceGap
import UpChebPriceRun
import UpChebPriceGround
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)

set_option maxHeartbeats 2600000 in
theorem LocalBatch.run {gain : ℝ}
    (h : LocalBatch v X V U (fl v) L Sum.inl o P A.m gain) (hP : P.Lifts) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∃ w : ℝ, 0 ≤ w ∧ ((2*N:ℕ):ℝ)/2*(fl v).w ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
      ∀ (H : ℝ) (top : Option (Whole m k) → ℝ) (s N₁ : ℕ), [NeZero s] → [NeZero N₁] →
      Pace o top R w → s*v.resPrime.val^l ∣ N₁ →
      ∀ (W : WindowPrice.System E) {G : ℕ} {Z Y₂ : Type} [Fintype Z] [Finite Y₂]
        [Nonempty Y₂] {A₂ : Env Y₂} (S : Signals (Whole m k) E X Y G) (c : Run Z S o N)
        (T₂ : Test E A₂) {z : Z → Y₂ → Γ → 𝓞 E}
        (hz : ∀ j, A₂.Typed (c.B.c j).I (z j)) (d₀ : Z → ℝ),
      (∀ j, c.d j = d₀ j + R) → (∀ j r, c.B.top j r = d₀ j + top r) →
      (∀ u, 0 ≤ d₀ u) → (∀ u, R ≤ H - d₀ u) →
      (∀ u, c₀ * |natDepth v.resPrime s| ≤ H-d₀ u-R) →
      let T₁ := (S.scheduledPlan hζ V U fee D A c.aux).test
      (∀ L₀ : ScaledModel v S.κ, Ground v c.B.c (boardValues c.B) d₀ H s T₁ L₀ ∧
        Ground v c.B.c z d₀ H s T₂ L₀ ∧
        ∀ W : World L₀.series, ∀ y, W.Sees (T₁.read L₀) y →
          ∀ u j g e, 0 < A.orders j g e →
            Cold.Emits L₀ W g⁻¹ (c.B.c u).J ((A.m.band e).scale S.κ S.hk) (A.orders j g e) H
              (fun n w => c.B.Φ u (Pi.single (.inl (.inl j)) 1) (y n w))) →
      let G₁ := hotRows (fl v) L
      let heights u j := d₀ u + panelDepth top R (2*N) (fl v) (I₀) j
      let r₀ := Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c
      r₀.warm W v + (W.W v S.κ).cost (T₂ + ∑ j, stamp (hz j) H N₁) ≤
        (W.W v S.κ).cost (mixed (boardValues_typed c.B c.ht) hz G₁ heights T₁ T₂) +
        ∑ u, (c.B.c u).J.mass * ((H-d₀ u) *
          (Nat.card (Γ) * (Module.finrank ℚ E * (Real.log N₁ - Real.log s))) -
          (gain + panelMass (t:=t) N X U top)) := by
  obtain ⟨p,hp,τ,d,value,ht,hb,hgain⟩ := h
  obtain ⟨c,hc,hgap⟩ := gap_bound v (levelsFor X t v.resPrime) t V p τ
  obtain ⟨w,hw,hf,hq⟩ := run_exchange (a:=a) (q:=q) (i:=i) hr hζ V U fee D A v p τ d L o hb hP hp ht
  refine ⟨c,hc,w,hw,hf,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  intro H top s N₁ _ _ hsp hs W G Z Y₂ _ _ _ A₂ S B T₂ z hz d₀ hd ht' ht₀ hH hg T₁ he G₁ heights r₀
  refine (hl H top s N₁ hsp hs W S B T₂ hz d₀ hd ht' ht₀ hH
    (fun u => hgap s _ (hg u)) he).trans (add_le_add le_rfl ?_)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hgain top) _) (B.B.c j).J.mass_pos.le
end
end Erdos137.Price
#print axioms Erdos137.Price.LocalBatch.run
