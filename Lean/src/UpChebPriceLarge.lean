import UpChebPricePast
import UpChebPriceArchive
import UpChebPriceCross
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


open Real NeutralSubstitution
variable [NeZero N₀]
set_option maxHeartbeats 3200000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem Assembly.large_sum (d₀ : Z → ℝ)
    (he : c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀))
    (lower : Jets.Lower E)
    {M₁ : Type} {K₁ : Sector} {f : p.signals.S → M₁} {H : ℝ}
    (hf : p.signals.env.Typed K₁ f) (hh : 0 ≤ H)
    (hd : ∀ j, c.d j ≤ H) (hd₀ : ∀ j, d₀ j ≤ H)
    (F₁ : Z → M₁ → GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J → 𝓞 E)
    (hF₁ : ∀ j, boardValues c.B j = F₁ j ∘ f)
    (x : ↥p.old → Historic p.B)
    (hm : ∀ j : ↥p.old, (x j).matchesOld (p.tracks j))
    (T : Finset (FinPlace E)) (k cap ε ξ : ℝ)
    (hk : 0 ≤ k) (hκ : 0 ≤ k * (p.errors + rawSize K₁ f H))
    (ht : ∀ j, 1 ≤ Up.factor (x j).j * (k*p.B.H))
    (hc : ∀ j, covered T t (x j).d)
    (hret : ∀ j, returns A.m (cells hζ V fee D (x j).j) (x j).σ
      ((packet hζ 1 t (cells hζ V fee D (x j).j)).R / Fintype.card Gal(E/ℚ) - ε) (x j).d)
    (hu : ∀ v ∈ T, v ∉ baseSupport E a ∧ v.abv (discr E) = 1 ∧
      k * (log v.resPrime.val / v.resPrime.val) ≤ 1)
    (hb : weighted T (fun v => log v.resPrime.val / v.resPrime.val) ≤ cap)
    (hsmall : (oldRate hζ V fee D p.B.pastMean - ξ) * p.B.scale +
      k*(p.errors + rawSize K₁ f H)*cap ≤ oldYield hζ V fee D p.old x ε) :
    oldRate hζ V fee D p.B.pastMean - ξ ≤ lossOn (rx) W T := by
  obtain ⟨r,hearn,hprofit⟩ := old_income hζ V U fee D A p.old x hc hret
  refine old_cross T W (rx) k _ cap _ ξ _ _ hκ hb hprofit ?_ hsmall
  intro v hv
  obtain ⟨hv',hn,h₁⟩ := hu v hv
  have h₀ := mul_nonneg hk (div_pos (prime_log_pos v.resPrime) (prime_pos v.resPrime)).le
  have hh' := mul_nonneg h₀ p.hb
  have hpay := old_collection hζ V U fee D A p.tracks p.old x hm lower hn hh'
    (fun j => old_scale v.resPrime (ht j)) (f:=fun j => r j v) (fun j => hearn j v)
  exact Assembly.large_loss (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L p c d₀ he v hv'
    lower ⟨h₀,h₁⟩ hpay hf hh hd hd₀ F₁ hF₁
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.large_sum
