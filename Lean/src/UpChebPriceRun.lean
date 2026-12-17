import UpChebPriceBase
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
  (v : FinPlace E) {P : Jets.Prism v.resPrime E} {b : ℕ}
  (p : Mesh v.resPrime.val) (τ : ↥p.s → ℝ)
  (d : ↥p.s → Branch E b → Fin (2*N+1) → ℕ)
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)

set_option maxHeartbeats 1700000 in
theorem run_exchange {value : ↥p.s → ℝ}
    (h : SharedBatch v V U b t p.band τ d (fl v) L Sum.inl o P value)
    (hP : P.Lifts)
    (hp : ∀ u ∈ anchors A.m b v.resPrime.val, 1 ≤ u → u < v.resPrime.val → u ∈ p.s)
    (ht : ∀ j, τ j ∈ Set.Ioo (1/(p.band j).hi) (1/(p.band j).lo)) :
    ∃ w : ℝ, 0 ≤ w ∧ ((2*N:ℕ):ℝ)/2*(fl v).w ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
      ∀ (H : ℝ) (top : Option (Whole m k) → ℝ) (s N₁ : ℕ), [NeZero s] → [NeZero N₁] →
      Pace o top R w → s*v.resPrime.val^l ∣ N₁ →
      ∀ (W : WindowPrice.System E) {G : ℕ} {Z Y₂ : Type} [Fintype Z] [Finite Y₂]
        [Nonempty Y₂] {A₂ : Env Y₂} (S : Signals (Whole m k) E X Y G) (c : Run Z S o N)
        (T₂ : Test E A₂) {z : Z → Y₂ → Γ → 𝓞 E}
        (hz : ∀ j, A₂.Typed (c.B.c j).I (z j)) (d₀ : Z → ℝ),
      (∀ j, c.d j = d₀ j + R) → (∀ j r, c.B.top j r = d₀ j + top r) →
      (∀ u, 0 ≤ d₀ u) → (∀ u, R ≤ H - d₀ u) →
      (∀ u j y k, marks v b t (τ j) (V y) k * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^k.1.val) ≤ (p.band j).lo * (H-d₀ u-R)) →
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
          ∑ j, (value j + nominal v U b t p.band τ d top j)) := by
  obtain ⟨w,hw,hf,hq⟩ := h.exchange hP (fun j => p.top _ j.property)
  refine ⟨w,hw,hf,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  intro H top s N₁ _ _ hsp hs W G Z Y₂ _ _ _ A₂ S c T₂ z hz d₀ hd hb ht₀ hH hg T₁ he G₁ heights r₀
  have hf' : r₀.flagged v = alone (boardValues_typed c.B c.ht) G₁ heights T₁ :=
    board_flagged hζ V U fee D A S c.B L o c.d c.hs c.ht c.T c.aux c.pure fl
      (discount (t:=t) hζ Z (2*N) X U) d₀ R top hd hb v
  rw [Reading.warm,hf']
  refine hl H top s N₁ hsp hs S.hk W T₁ T₂ (boardValues_typed c.B c.ht) hz d₀ ht₀ hH hg ?_
  intro L₀
  refine ⟨(he L₀).1,(he L₀).2.1,tagged_of_orders A c.B.c (boardValues c.B) Sum.inl
    S.hk p hp ht ?_⟩
  intro W₀ y hy u j g e hj
  have eq (i) (w) : c.B.Φ u (Pi.single (.inl (.inl j)) 1) (y i w) =
      boardValues c.B u (y i w) (.inl (.inl j)) := by
    unfold boardValues
    apply congrFun
    apply congrArg (c.B.Φ u)
    funext k
    simp only [Pi.single_apply]
    split_ifs <;> rfl
  simpa only [eq] using (he L₀).2.2 W₀ y hy u j g e hj
end
end Erdos137.Price
#print axioms Erdos137.Price.run_exchange
