import UpChebPriceRaw
import UpChebLoss
import PriceOldWarm
import UpChebEnlarge
import UpChebShadowPanel
import UpChebPriceReady
import PricePriorChange
namespace Erdos137.Price
open Erdos137.Taps.Panel Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq J] [Fintype J] [Fintype Z]
  [IsGalois F E] {K : Type} [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra K E] [IsScalarTower F K E] {r : 𝓞 F} (hr : r^2=3)
  (hF : Module.finrank ℚ F = 2) {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) {X Y G N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {S : Signals J E X Y G}

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  {o : Option J → ℕ} (P : Joint.Common E) (z : Fin 2 → 𝓞 E)


variable {N₀ : ℕ} {W : WindowPrice.System E} (p : Assembly W A G N₀)
  (c : Run Z p.signals o N)


open Erdos137.Taps
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c

set_option maxHeartbeats 2100000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem Assembly.large_place (v : FinPlace E) (hv : v ∉ baseSupport E a) :
    (rx).warm W v ≤ (W.W v p.B.κ).cost (rx).neutral := by
  have hl : ∀ j l, (Erdos137.Taps.Panel.w (J:=J) (Z:=Z) fl (2*N) v j l) ≤ 0 := by
    rintro (k|⟨k,j⟩) l
    · change ((l.val:ℝ) - ((2*N:ℕ):ℝ)/2) * scaleW a v.resPrime ≤ 0
      rw [(extra_null hv).1,mul_zero]
    exact le_rfl
  refine (W.W_transfer v p.B.hk).cost_le fun L₀ => ?_
  simp only [Run.read,Signals.read,Run.test,commands,Family.taps]
  let H₀ := Panel.H (J:=J) (Z:=Z) fl (2*N) v
  let w₀ := Panel.w (J:=J) (Z:=Z) fl (2*N) v
  have hu (T : Test E p.signals.env) :
      (T + ∑ j, (c.B.bundle j).rotated (H₀ j) (w₀ j)).read L₀ ≤
        (T + ∑ j, (c.B.bundle j).taps 0).read L₀ := by
    rw [Test.read_add,Test.read_add,Test.read_sum,Test.read_sum]
    exact sup_le_sup le_rfl (Finset.sup_mono_fun fun j _ => (c.B.bundle j).unweighted _ _ (hl j))
  exact hu _

set_option maxHeartbeats 2500000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem Assembly.large_neutral (d₀ : Z → ℝ)
    (he : c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀)) :
    (rx).neutral = (p.signals.scheduledPlan hζ V U fee D A
      (p.aux (attachment c.B c.ht L o c.d c.hs d₀))).test := by
  change (p.signals.scheduledPlan hζ V U fee D A
    (c.B.diffTest L o c.d c.hs c.ht + c.aux)).test + Family.taps c.B.bundle 0 = _
  rw [he,test_edges,test_edges]
  unfold attachment aux fullAux withSide
  have hrw {α : Type} [AddCommMonoid α] (d A b x e y t : α) :
      d + (A + (b+x)) + e + y + t = A + (b + (d+t+x)) + e + y := by ac_rfl
  exact hrw _ _ _ _ _ _ _

variable [NeZero N₀]
set_option maxHeartbeats 2900000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem Assembly.large_loss (d₀ : Z → ℝ)
    (he : c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀))
    (v : FinPlace E) (hv : v ∉ baseSupport E a)
    {s gain : ℝ} (lower : Jets.Lower E) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hw : WarmUB v p.B.κ ((archived p.tracks p.old).scale s)
      (baseWindows hζ V U fee D A p.B (s*p.B.H)) (s*p.oldCost - gain))
    {M₁ : Type} {K₁ : Sector} {f : p.signals.S → M₁} {H : ℝ}
    (hf : p.signals.env.Typed K₁ f) (hh : 0 ≤ H)
    (hd : ∀ j, c.d j ≤ H) (hd₀ : ∀ j, d₀ j ≤ H)
    (F₁ : Z → M₁ → GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J → 𝓞 E)
    (hF₁ : ∀ j, boardValues c.B j = F₁ j ∘ f) :
    gain - s*(p.errors + rawSize K₁ f H) ≤ (rx).cold W - (rx).warm W v := by
  refine le_trans ?_ (sub_le_sub_left
    (Assembly.large_place (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L p c v hv) _)
  rw [Reading.cold,Assembly.large_neutral (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L p c d₀ he]
  exact p.old_pay lower hs hw (attach_pure c.B c.ht L o c.d c.hs d₀)
    (attach_upper c.B c.ht L o c.d c.hs d₀ W.v₀ hf hh hd hd₀ F₁ hF₁)

end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.large_loss
