import UpChebPriceFrame
import ScalarFrameCarrySupport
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


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}
namespace StageRun
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c

structure Budget (C : ℝ) where
  scaled : u.p.s = ((G:ℝ)^190)⁻¹
  deep : u.p.T = (G:ℝ)^250
  full : u.p.B.H = (G:ℝ)^300
  nonneg : 0 ≤ u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err
  H : ℝ
  height : 0 ≤ H
  limited : H ≤ (G:ℝ)^110
  floor : ∀ j, u.d j ≤ H
  roof : ∀ j, u.d j + R ≤ H
  M₁ : Type
  M₂ : Type
  I₁ : Sector
  I₂ : Sector
  f₁ : u.p.signals.S → M₁
  f₂ : u.Y₂ → M₂
  hf₁ : u.p.signals.env.Typed I₁ f₁
  hf₂ : u.A₂.Typed I₂ f₂
  F₁ : Z → M₁ → Γ → 𝓞 E
  F₂ : Z → M₂ → Γ → 𝓞 E
  rows : ∀ j, boardValues u.B j = F₁ j ∘ f₁
  letters : ∀ j, u.z j = F₂ j ∘ f₂
  raw : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err +
    2*rawSize I₁ f₁ H + rawSize I₂ f₂ H ≤ u.p.B.scale * (C * (G:ℝ)^110)

structure Input where
  Q : Type
  [fin : Finite Q]
  code : u.p.Y₁ → Q
  const : ∀ x y : u.p.signals.S, u.p.xmod x.1 = u.p.xmod y.1 → code x.2 = code y.2 →
        ∀ j l, modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)
  tap : ∀ v : FinPlace E, ∀ L₀ : ScaledModel v u.p.signals.κ,
    Read.tap (up u.p.T) (fun _ => code) ≤ u.p.U₁.read L₀
attribute [instance] Input.fin

open Real
def account (n : ℕ) (v : FinPlace E) (gain η : ℝ) :=
  priorRate hζ v V fee D + (∑ j, (packet hζ 1 t (V j)).R) *
    (multAt s v * log v.resPrime.val) + gain - η - u.gap n v -
      cold (a:=a) (q:=q) (i:=i) hr L u v ≤
    ((rx).cold W - (rx).warm W v)/(rx).scale

set_option maxHeartbeats 2600000 in
theorem cp_nat_norm (p : Nat.Primes) (s : ℕ) :
    ‖(s : ℂ_[p])‖ = ‖(s : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap']

set_option maxHeartbeats 1800000 in
omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem depth [NeZero s] (v : FinPlace E) :
    |natDepth v.resPrime s| = multAt s v * log v.resPrime.val := by
  have hp : 1 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [natDepth, cp_nat_norm,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (NeZero.ne s)),
    Padic.valuation_natCast,zpow_neg,zpow_natCast]
  change |-log (((v.resPrime.val:ℝ)^(multAt s v))⁻¹)| = _
  rw [log_inv,neg_neg,log_pow,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_pos hp).le)]

theorem depth_space (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, C * (G:ℝ)^40 + (G:ℝ)^110 ≤ (G:ℝ)^250 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max C 2))]
    with G hg
  have h₀ : (2:ℝ) ≤ G := (le_max_right ..).trans hg
  have hG : (1:ℝ) ≤ G := by linarith
  calc
    _ ≤ (G:ℝ)^41 + (G:ℝ)^110 := by
      rw [pow_succ' (G:ℝ) 40]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans hg) (by positivity)) _
    _ ≤ (G:ℝ)^110 + (G:ℝ)^110 :=
      add_le_add_left (pow_le_pow_right₀ hG (by decide)) _
    _ ≤ (G:ℝ)^111 := by
      rw [pow_succ' (G:ℝ) 110,← two_mul]
      exact mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ ≤ _ := pow_le_pow_right₀ hG (by decide)
variable {K₁ : Type} [Field K₁] [NumberField K₁] [IsGalois ℚ K₁] [Algebra K₁ E]
  (hm : M.Prime) (hg : IntermediateField.adjoin K₁ ({ζ} : Set E) = ⊤) (hu : Up.good K₁ M)

omit [Fintype α] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E] in
theorem graphBasis_eq (l : Whole m k) :
    (Pi.single (.inl (.inl l)) 1 : Γ → 𝓞 E) = graphBasis (.inl l) := by
  unfold graphBasis
  congr 1
  exact Subsingleton.elim _ _

set_option maxHeartbeats 4000000 in
include hm hg hu in
theorem at_place {gain : ℝ}
    (h : LocalBatch v X V U (fl v) L Sum.inl o P A.m gain) (hP : P.Lifts)
    (hz₀ : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y)
    (K₀ C η : ℝ) (hη : 0 < η) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
    ∀ᶠ G : ℕ in atTop, ∀ {top : Option (Whole m k) → ℝ} {s n : ℕ},
      [NeZero s] → [NeZero n] → Pace o top R w → s * v.resPrime.val^l ∣ n →
      multAt s v * log v.resPrime.val ≤ K₀ * (G:ℝ)^40 →
      ∀ {W : WindowPrice.System E} {Z : Type} [Fintype Z] (u : StageRun W A o Z G N s top R),
      u.Budget C → u.Input →
      account (a:=a) (q:=q) (i:=i) hr L u n v gain η := by
  let _ := Jets.jets E
  have lower := Jets.lower E (Jets.prisms E)
  obtain ⟨c₀,hc₀,w,hw,hf,hq⟩ := LocalBatch.paid (a:=a) (q:=q) (i:=i)
    hr hζ V U fee D A v L o hm hg hu h hP hz₀ hc K₀ C η hη
  refine ⟨w,hw,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  filter_upwards [hl,depth_space (c₀*K₀)] with G hap hd
  intro top s n _ _ hpace hn hK W Z _ u b e
  have hdeep j : c₀ * |natDepth v.resPrime s| ≤ u.p.T-u.d j-R := by
    rw [depth v,b.deep]
    linarith only [mul_le_mul_of_nonneg_left hK hc₀,hd,b.limited,b.roof j]
  have hmix : ∀ j l, u.c.B.Φ j (Pi.single (.inl (.inl l)) 1) =
      mix u.p.B u.p.F (extraStage u.p.B u.p.F u.p.Y u.p.A₁) l (u.b j l) := by
    intro j l
    rw [graphBasis_eq]
    exact u.mixes j l
  have hp := hap top s n hpace hn W u.p (multAt s v) (mult_dvd s v) hK b.scaled
    b.deep b.full lower u.c u.reserve u.hz u.d u.reserve_pure (fun _ => rfl) u.near u.pos
    (fun j => by linarith only [u.cap j]) hdeep rfl u.aligned u.mass u.b hmix e.code
    e.const (fun L₀ => ⟨e.tap v L₀,u.grounded v L₀⟩)
  exact hp b.H b.height b.floor
    (fun j l => (add_le_add le_rfl (hpace.panel hf l).2).trans (b.roof j))
    b.hf₁ b.hf₂ b.F₁ b.F₂ b.rows b.letters b.raw

open Erdos137.Scalar.Frame.Cold.Prior
omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem mult_le (v : FinPlace E) (s : ℕ) [NeZero s] :
    multAt s v * log v.resPrime.val ≤ log s := by
  have h : 0 < v.resPrime.val := v.resPrime.property.pos
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd (NeZero.pos s) (mult_dvd s v))

def Paid (T : Finset (FinPlace E)) (gain : FinPlace E → ℝ)
    (K₀ C η w R : ℝ) (l G : ℕ) :=
    ∀ {top : Option (Whole m k) → ℝ} {s n : ℕ},
      [NeZero s] → [NeZero n] → Pace o top R w → s * (Carry.support T)^l ∣ n →
      log s ≤ K₀ * (G:ℝ)^40 →
      ∀ {W : WindowPrice.System E} {Z : Type} [Fintype Z] (u : StageRun W A o Z G N s top R),
      u.Budget C → u.Input → ∀ v ∈ T,
      account (a:=a) (q:=q) (i:=i) hr L u n v (gain v) η

set_option maxHeartbeats 2600000 in
include hm hg hu in
theorem uniform (T : Finset (FinPlace E)) (gain : FinPlace E → ℝ)
    (h : ∀ v ∈ T, ∃ P : Jets.Prism v.resPrime E, P.Lifts ∧
      LocalBatch v X V U (fl v) L Sum.inl o P A.m (gain v))
    (hz₀ : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y)
    (K₀ C η : ℝ) (hη : 0 < η) :
    ∃ w : ℝ, 1 ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ, ∀ᶠ G : ℕ in atTop,
      Paid (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L T gain K₀ C η w R l G := by
  choose P hp hb using fun v : ↥T => h v.val v.property
  choose w hw hr' using fun v : ↥T =>
    at_place (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr v.val L hm hg hu (hb v) (hp v)
      hz₀ hc K₀ C η hη
  obtain ⟨b,hb'⟩ := (Set.finite_range w).bddAbove
  refine ⟨max 1 b,le_max_left ..,fun R => ?_⟩
  choose l hl using fun v => hr' v R
  obtain ⟨a₀,ha⟩ := (Set.finite_range l).bddAbove
  refine ⟨a₀,?_⟩
  filter_upwards [eventually_all.mpr hl] with G hg
  intro top s n _ _ hpace hn hlog W Z _ u b' e v hv
  let qv : ↥T := ⟨v,hv⟩
  have hd : v.resPrime.val^(l qv) ∣ (Carry.support T)^a₀ :=
    (pow_dvd_pow_of_dvd (Carry.support_dvd v hv) _).trans
      (pow_dvd_pow _ (ha (Set.mem_range_self qv)))
  exact hg qv (hpace.mono (hw qv) ((hb' (Set.mem_range_self qv)).trans (le_max_right ..)))
    ((mul_dvd_mul_left _ hd).trans hn) ((mult_le v s).trans hlog) u b' e
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.uniform
#print axioms Erdos137.Price.StageRun.at_place
