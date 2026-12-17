import UpFinalStageRun
import UpFinalCloseQuant

namespace Erdos137.FinalStage

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Taps Erdos137.Taps.Panel
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalClose
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

section ProgramHelpers

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

omit [IsTotallyComplex E] in
def stageRunProgram (u : StageRun W A o Z G N s top R)
    (hx : ∀ j, u.p.signals.env.Typed (u.B.c j).J (boardValues u.B j))
    (hz : ∀ j, u.A₂.Typed (u.B.c j).J (u.z j))
    (e e₀ e₁ : Fin rk ≃ Γ) (hot : Bool) (M₀ : Matrix Γ Γ (𝓞 E)) :
    RowProgram E (u.p.signals.env.prod u.A₂) (Env.atom default PUnit) (rk + rk) Z :=
  assembleProgram hx hz e e₀ e₁ hot M₀ u.d 0 0 0 (fun _ _ _ _ _ => rfl)

omit [IsTotallyComplex E] in
theorem stageRunProgram_aligned (u : StageRun W A o Z G N s top R)
    (hx : ∀ j, u.p.signals.env.Typed (u.B.c j).J (boardValues u.B j))
    (hz : ∀ j, u.A₂.Typed (u.B.c j).J (u.z j))
    (e e₀ e₁ : Fin rk ≃ Γ) (hot : Bool) (M₀ : Matrix Γ Γ (𝓞 E)) :
    Aligned (stageRunProgram u hx hz e e₀ e₁ hot M₀) e e₀ e₁ hot M₀
      u.d u.B.c (boardValues u.B) u.z :=
  assemble_aligned hx hz e e₀ e₁ hot M₀ u.d 0 0 0 (fun _ _ _ _ _ => rfl)

theorem cleanIncome_concave (u : StageRun W A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk + rk) Z)
    (g J : Fin (rk + rk) → ℝ) :
    ConcaveOn ℝ (orderedBox (rk + rk) R)
      (fun h => mainBill h g J - cleanIncome u P₀ h) := by
  have heq : (fun h => mainBill h g J - cleanIncome u P₀ h) =
      (fun h => mainBill h g J - (W.C.cost (P₀.xTest (joinedClean u) h) / u.p.signals.scale -
        (W.C.cost (joinedClean u) / u.p.signals.scale))) := by
    funext h
    simp only [cleanIncome, sub_div]
  rw [heq]
  exact P₀.x_concave (joinedClean u) W g J u.p.signals.scale_pos
    (W.C.cost (joinedClean u) / u.p.signals.scale) R

theorem select_clean_programs
    {Λ σ : Type} [Fintype Λ] [Nonempty Λ] [Fintype σ] [Nonempty σ]
    {steps : Λ → ℕ} {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {Choices : σ → Type} (allow : ∀ s, Choices s → Prop)
    (b : Whole m k → ℝ) (u : σ → ∀ j, StageRun W A o Z G N (steps j) top R)
    (B : σ → Λ → ℝ) (δ : ℝ)
    (e₀ : Fin rk ≃ Γ)
    (P₀ : ∀ s, Choices s → ∀ j, RowProgram E ((u s j).p.signals.env.prod (u s j).A₂)
      A₃ (rk + rk) Z)
    {Letters State Sites : Type} [Fintype Letters] [Nonempty Letters] [Fintype Sites]
    (child : ℕ → State → State → State → Prop)
    (step : State → Sites → Letters → ℝ) (price₀ : State → Λ → (Sites → Letters) → ℝ)
    (f : State → Λ → ((Sites → Letters) → ℝ) → ℝ)
    (D₀ : ℝ) (k₀ : ℕ) (x₀ : State) (ε : ℝ)
    {η ρ ξ : ℝ}
    (hs : ∀ y z, child k₀ x₀ y z →
      score step price₀ f D₀ z ≤ score step price₀ f D₀ y + η + ρ)
    (hR : 0 ≤ R) (he : 0 ≤ ξ) (hξ : Fintype.card Letters * (η + ρ) + ε ≤ ξ / 2)
    (hu : ∀ s x, allow s x → ∀ h ∈ orderedBox (rk + rk) R,
      Extension child step price₀ f D₀ k₀ x₀ ε
        (fun j => cleanIncome (u s j) (P₀ s x j) h -
          mainBill h (StageRun.programGain b u B δ e₀ P₀ s x j)
            (StageRun.programJet u e₀ P₀ s x j)))
    (hp : ∀ x : ∀ s, Choices s, (∀ s, allow s (x s)) →
      Nonempty (PairData (fun s => StageRun.programGain b u B δ e₀ P₀ s (x s))
        (fun s => StageRun.programJet u e₀ P₀ s (x s))
        (fun s j => cleanIncome (u s j) (P₀ s (x s) j) (innerPoint (rk + rk) R))
        (Extension child step price₀ f D₀ k₀ x₀ ε) R ξ)) :
    ∃ s, ∀ x, allow s x → ∀ h ∈ orderedBox (rk + rk) R,
      |(𝔼 j, physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
          (fun i => A.orders i τ' x'))
          (Fintype.card (Parts X Y)) (baseSizes E (Coordinates (2 * N) (Whole m k)) b)
          δ (B s j) e₀ (P₀ s x j).M h) -
        (𝔼 j, cleanIncome (u s j) (P₀ s x j) h)| ≤
        2 * ((rk + rk : ℕ) + 2 : ℝ) * (6 * ξ) := by
  refine select_paired child step price₀ f D₀ k₀ x₀ ε allow
    (StageRun.programGain b u B δ e₀ P₀) (StageRun.programJet u e₀ P₀)
    (fun s x j h => cleanIncome (u s j) (P₀ s x j) h) hs hR he hξ ?_ hu hp
  intro s x _ j
  exact cleanIncome_concave (u s j) (P₀ s x j) _ _

end ProgramHelpers

section AtTimeBridge

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} {hr : r ^ 2 = 3} {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
  {rows : Whole m k → Coordinates (2 * N) (Whole m k) → E}
  {d : Whole m k → ℕ}
  {H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E}
  {hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c)}
  {T : Finset (FinPlace E)}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2 * N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem exists_mass_delta (R : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ massError E δ R n ≤ η := by
  obtain ⟨D₀, hD₀⟩ := (D5.mass_small E R n hη).exists
  exact ⟨Real.exp (-D₀), Real.exp_pos (-D₀), hD₀⟩

omit [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Algebra F E]
  [Algebra K E] [IsScalarTower F K E] [IsGalois ℚ K] [IsTotallyComplex E] in
theorem eventually_edge_transfer_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop,
      2 * (2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ η := by
  let c : ℝ := 16 * edgeCount hζ V U fee D A
  have hc : 0 ≤ c := by
    have he : 0 ≤ edgeCount hζ V U fee D A := by
      unfold edgeCount
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have ht : Tendsto (fun G : ℕ => c * (eps G * (G : ℝ) ^ 300)) atTop (𝓝 0) := by
    simpa using (Calendar.decay 300).const_mul c
  refine (ht.eventually (gt_mem_nhds hη)).mono fun G hG => ?_
  have hmul : 2 * (2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) =
      c * (eps G * (G : ℝ) ^ 300) := by
    dsimp only [c]; ring
  rw [hmul]
  exact hG.le

set_option maxHeartbeats 400000 in
theorem stageRun_cold_and_change_of_clean_fit
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {Z : Type} [Fintype Z] {τ G : ℕ} {b : ℕ → ℕ}
    {S : Signals (Whole m k) E X Y G}
    (u : ∀ j : Fin (τ + 1), StageRun P₀.P A o Z G N (b j) ps.top ps.R)
    (hu_full : ∀ j, (u j).p.B.H = (G : ℝ) ^ 300)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    {δ_mass ε_clean ε' err : ℝ} (hδ : 0 < δ_mass)
    (hclean_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l => A.orders l τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l => (packet hζ 1 t (V l)).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pm v hv j) h)| ≤ ε_clean)
    (hclean_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l => A.orders l τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l => (packet hζ 1 t (V l)).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pp j) h)| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    (∀ v ∈ T,
      (𝔼 j, StageRun.cold (a := a) (q := q) (i := i) hr (graphRows rows d H hi) (u j) v) ≤
        D5.localBill (fun l => (packet hζ 1 t (V l)).B / Erdos364.Stability.degree E)
          rows d H hi o (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v) +
          ε') ∧
    (let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
     let s₀ := g.scale (fun w' => rawGraph w'
       (fun l => (packet hζ 1 t (V l)).B / Erdos364.Stability.degree E) rows d H) d 1
     let pred := predict (2 * N) (Module.finrank ℚ E) (Trace.profile X)
       (fun j => packet hζ 1 t (U j)) s₀
     let shifted := reduced (2 * N) (Module.finrank ℚ E) (Trace.profile X)
       (fun j => packet hζ 1 t (U j)) ps.top
     (𝔼 j, (Run.read (a := a) (q := q) (i := i) hr hζ V U fee D A
       (graphRows rows d H hi) (u j).c).change P₀.P) ≤
       (𝔼 j : Fin (τ + 1),
         (pred (S.widthMean - Real.log (b j)) shifted -
          pred (S.widthMean - Real.log (b j)) ps.top)) + err) := by
  let b₀ : Whole m k → ℝ := fun l => (packet hζ 1 t (V l)).B / Erdos364.Stability.degree E
  let B_rate : Fin (τ + 1) → ℝ := fun j => Module.finrank ℚ E * (S.widthMean - Real.log (b j))
  let ε_tr : ℝ := 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))
  have htr_m : ∀ v (hv : v ∈ T) j, ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(u j).income (Pm v hv j) (P₀.P.C.cost (u j).seedTest) h - cleanIncome (u j) (Pm v hv j) h| ≤ ε_tr := by
    intro v hv j h _
    have hs := abs_income_sub_cleanIncome_rate (u j) (Pm v hv j) h
    rwa [hu_full j] at hs
  have htr_p : ∀ j, ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(u j).income (Pp j) (P₀.P.C.cost (u j).seedTest) h - cleanIncome (u j) (Pp j) h| ≤ ε_tr := by
    intro j h _
    have hs := abs_income_sub_cleanIncome_rate (u j) (Pp j) h
    rwa [hu_full j] at hs
  have hfit_p : StageRun.ProgramFit b₀ u B_rate δ_mass e₀ Pp (ε_clean + ε_tr) :=
    programFit_of_clean_fit b₀ u B_rate δ_mass e₀ Pp hclean_p htr_p
  refine ⟨?_, ?_⟩
  · intro v hv
    have hfit_m : StageRun.ProgramFit b₀ u B_rate δ_mass e₀ (Pm v hv) (ε_clean + ε_tr) :=
      programFit_of_clean_fit b₀ u B_rate δ_mass e₀ (Pm v hv) (hclean_m v hv) (htr_m v hv)
    have hcold := StageRun.cold_selected (a := a) (q := q) (i := i) hr v rows d H hi b₀ u
      B_rate δ_mass e₀ e₁ (Pm v hv) Pp facts.hX1 facts.ho facts.hb_nn ps.pace_c
      (ps.hfl v hv) hδ facts.hl_ind facts.hbeta (am v hv) ap hfit_m hfit_p
    linarith only [hcold, hε']
  · have hchg := StageRun.change_selected (a := a) (q := q) (i := i) hr rows d H hi b₀ u
      δ_mass e₀ e₁ (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E))
      (fun j => S.widthMean - Real.log (b j)) Pp facts.ho ps.pace_c ps.hΔ
      facts.hl_ind facts.hbeta ap hfit_p
    dsimp only [ε_tr] at hchg
    exact hchg.trans (add_le_add_right herr _)

set_option maxHeartbeats 400000 in
theorem stageRun_atTime_of_clean_fit
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w radius C ξ ε' err : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G y : ℕ} {δ : Type} [Fintype δ] {d_band : δ → Band} {r' : δ → Parts X Y} {θ : ℝ}
    (hd_band : (∑ j, (d_band j).len) + Fintype.card δ * (Real.log t + 3) ≤ (G : ℝ) ^ 80)
    (S : Signals (Whole m k) E X Y G) (hS_wid : S.widths hζ V fee D y)
    (Z : Type) [Fintype Z] (τ : ℕ) (b : ℕ → ℕ) (hb_ne : ∀ n, NeZero (b n))
    (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ + 1), StageRun P₀.P A o Z G N (b j) ps.top ps.R)
    (hu_sig : ∀ j, (u j).p.signals = S)
    (h_dvd : ∀ j : Fin (τ + 1), b j * (Carry.support T) ^ l ∣ b (j.val + res.a))
    (h_log : ∀ j : Fin (τ + 1), Real.log (b j) ≤ radius * (G : ℝ) ^ 40)
    (h_units : ∀ j : Fin (τ + 1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (h_budget : ∀ j, Nonempty ((u j).Budget C))
    (h_input : ∀ j, Nonempty (u j).Input)
    (h_old : ∀ j, Nonempty (OldLayout hζ V U fee D A d_band r' θ (u j).p))
    (h_gap : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val + res.a)) v)
    (h_fee : ∀ j, S.κ * (u j).c.aux.fee ≤ err / 4 * S.scale)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    {δ_mass ε_clean : ℝ} (hδ : 0 < δ_mass)
    (hclean_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pm v hv j) h)| ≤ ε_clean)
    (hclean_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pp j) h)| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o
      (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
    StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
      hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y ps.R
      d_band r' θ := by
  have hu_full : ∀ j, (u j).p.B.H = (G : ℝ) ^ 300 := fun j => (h_budget j).some.full
  obtain ⟨hcold, hchg⟩ := stageRun_cold_and_change_of_clean_fit facts P₀ ps u (S := S) hu_full
    e₀ e₁ Pm Pp am ap hδ hclean_m hclean_p hε' herr
  refine ⟨hd_band, S, hS_wid, Z, ‹Fintype Z›, τ, b, hb_ne, res, ps.top, u, ?_⟩
  exact ⟨hu_sig, ps.pace_w, h_dvd, h_log, h_units, h_budget, h_input, h_old, h_gap, hcold, h_fee, hchg⟩

omit [IsTotallyComplex E] [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E] [IsGalois ℚ K] in
theorem eventually_clean_atTime_bounds (R ε' err : ℝ) (n : ℕ)
    (hε' : 0 < ε') (herr : 0 < err) :
    ∃ δ_mass : ℝ, 0 < δ_mass ∧
      ∀ᶠ G : ℕ in atTop,
        ∀ ε_clean : ℝ, ε_clean ≤ min (ε' / 8) (err / 4) →
          2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
            massError E δ_mass R n ≤ ε' ∧
          2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err := by
  obtain ⟨δ_mass, hδ_pos, hmass⟩ := exists_mass_delta (E := E) R n (half_pos hε')
  let η : ℝ := min (ε' / 4) (err / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨δ_mass, hδ_pos, ?_⟩
  refine (eventually_edge_transfer_le (hζ := hζ) (V := V) (U := U) (fee := fee)
    (D := D) (A := A) hη).mono fun G hG ε_clean hε_clean => ?_
  have hG1 : 2 * (2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ ε' / 4 :=
    hG.trans (min_le_left _ _)
  have hG2 : 2 * (2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err / 2 :=
    hG.trans (min_le_right _ _)
  have hc1 : ε_clean ≤ ε' / 8 := hε_clean.trans (min_le_left _ _)
  have hc2 : ε_clean ≤ err / 4 := hε_clean.trans (min_le_right _ _)
  constructor <;> linarith

set_option maxHeartbeats 400000 in
theorem stageRun_atTime_of_gain_fit
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w radius C ξ ε' err : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G y : ℕ} {δ : Type} [Fintype δ] {d_band : δ → Band} {r' : δ → Parts X Y} {θ : ℝ}
    (hd_band : (∑ j, (d_band j).len) + Fintype.card δ * (Real.log t + 3) ≤ (G : ℝ) ^ 80)
    (S : Signals (Whole m k) E X Y G) (hS_wid : S.widths hζ V fee D y)
    (Z : Type) [Fintype Z] (τ : ℕ) (b : ℕ → ℕ) (hb_ne : ∀ n, NeZero (b n))
    (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ + 1), StageRun P₀.P A o Z G N (b j) ps.top ps.R)
    (hu_sig : ∀ j, (u j).p.signals = S)
    (h_dvd : ∀ j : Fin (τ + 1), b j * (Carry.support T) ^ l ∣ b (j.val + res.a))
    (h_log : ∀ j : Fin (τ + 1), Real.log (b j) ≤ radius * (G : ℝ) ^ 40)
    (h_units : ∀ j : Fin (τ + 1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (h_budget : ∀ j, Nonempty ((u j).Budget C))
    (h_input : ∀ j, Nonempty (u j).Input)
    (h_old : ∀ j, Nonempty (OldLayout hζ V U fee D A d_band r' θ (u j).p))
    (h_gap : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val + res.a)) v)
    (h_fee : ∀ j, S.κ * (u j).c.aux.fee ≤ err / 4 * S.scale)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk) Z)
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (gain_m : ∀ v ∈ T, Fin (τ + 1) → (Fin (rk + rk) → ℝ) → ℝ)
    (gain_p : Fin (τ + 1) → (Fin (rk + rk) → ℝ) → ℝ)
    (hgain_m : ∀ v (hv : v ∈ T) j, ∀ h ∈ orderedBox (rk + rk) ps.R,
      gain_m v hv j h = cleanIncome (u j) (Pm v hv j) h)
    (hgain_p : ∀ j, ∀ h ∈ orderedBox (rk + rk) ps.R,
      gain_p j h = cleanIncome (u j) (Pp j) h)
    {δ_mass ε_clean : ℝ} (hδ : 0 < δ_mass)
    (hfit_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), gain_m v hv j h)| ≤ ε_clean)
    (hfit_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), gain_p j h)| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o
      (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
    StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
      hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y ps.R
      d_band r' θ := by
  have hclean_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pm v hv j) h)| ≤ ε_clean := by
    intro v hv h hh
    have hsum : (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pm v hv j) h) =
        (𝔼 j : Fin (τ + 1), gain_m v hv j h) := by
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
      congr 1
      refine Finset.sum_congr rfl fun j _ => (hgain_m v hv j h hh).symm
    rw [hsum]
    exact hfit_m v hv h hh
  have hclean_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pp j) h)| ≤ ε_clean := by
    intro h hh
    have hsum : (𝔼 j : Fin (τ + 1), cleanIncome (u j) (Pp j) h) =
        (𝔼 j : Fin (τ + 1), gain_p j h) := by
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
      congr 1
      refine Finset.sum_congr rfl fun j _ => (hgain_p j h hh).symm
    rw [hsum]
    exact hfit_p h hh
  exact stageRun_atTime_of_clean_fit facts P₀ ps hd_band S hS_wid Z τ b hb_ne res u hu_sig
    h_dvd h_log h_units h_budget h_input h_old h_gap h_fee e₀ e₁ Pm Pp am ap hδ
    hclean_m hclean_p hε' herr

set_option maxHeartbeats 400000 in
theorem stageRun_atTime_of_split_fit
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w radius C ξ ε' err : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G y : ℕ} {δ : Type} [Fintype δ] {d_band : δ → Band} {r' : δ → Parts X Y} {θ : ℝ}
    (hd_band : (∑ j, (d_band j).len) + Fintype.card δ * (Real.log t + 3) ≤ (G : ℝ) ^ 80)
    (S : Signals (Whole m k) E X Y G) (hS_wid : S.widths hζ V fee D y)
    {b_s : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk + rk) + (rk + rk))}
    (τ : ℕ) (b : ℕ → ℕ) (hb_ne : ∀ n, NeZero (b n))
    (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ + 1),
      StageRun P₀.P A o (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
        G N (b j) ps.top ps.R)
    [∀ j, Fintype (u j).Y₂]
    (hu_sig : ∀ j, (u j).p.signals = S)
    (h_dvd : ∀ j : Fin (τ + 1), b j * (Carry.support T) ^ l ∣ b (j.val + res.a))
    (h_log : ∀ j : Fin (τ + 1), Real.log (b j) ≤ radius * (G : ℝ) ^ 40)
    (h_units : ∀ j : Fin (τ + 1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (h_budget : ∀ j, Nonempty ((u j).Budget C))
    (h_input : ∀ j, Nonempty (u j).Input)
    (h_old : ∀ j, Nonempty (OldLayout hζ V U fee D A d_band r' θ (u j).p))
    (h_gap : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val + res.a)) v)
    (h_fee : ∀ j, S.κ * (u j).c.aux.fee ≤ err / 4 * S.scale)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    {Λ_s Y_act Y_blank σ_s : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (j_map : Fin (τ + 1) → Λ_s)
    (F_m : ∀ v ∈ T, ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (F_p : ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (x_st : State E σ_s G ((rk + rk) + (rk + rk)))
    (D₁_s H_s : ℝ)
    (L_m : ∀ v ∈ T, Fin (τ + 1) → Factor E (rk + rk))
    (L_p : Fin (τ + 1) → Factor E (rk + rk))
    (π₁ : ∀ j : Fin (τ + 1), Y_act → (u j).p.signals.S)
    (hf₁ : ∀ j : Fin (τ + 1), A_act.Local (u j).p.signals.env (π₁ j))
    (hcost : ∀ j (T₀ : Test E ((u j).p.signals.env.prod (u j).A₂)),
      P₀.P.C.cost (T₀.pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j))) = P₀.P.C.cost T₀)
    (hsm_scale : ∀ v (hv : v ∈ T) j, (F_m v hv j).scale = (u j).p.signals.scale)
    (hsp_scale : ∀ j, (F_p j).scale = (u j).p.signals.scale)
    (hsm_S : ∀ v (hv : v ∈ T) j,
      (F_m v hv j).S (j_map j) = (joinedClean (u j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j)))
    (hsp_S : ∀ j,
      (F_p j).S (j_map j) = (joinedClean (u j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j)))
    (hsm_c : ∀ v (hv : v ∈ T) j i', (F_m v hv j).c i'.1 = (Pm v hv j).c i')
    (hsp_c : ∀ j i', (F_p j).c i'.1 = (Pp j).c i')
    (hsm_d : ∀ v (hv : v ∈ T) j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pm v hv j).d i')
    (hsp_d : ∀ j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pp j).d i')
    (hsm_M : ∀ v (hv : v ∈ T) j, (Pm v hv j).M = L_m v hv j)
    (hsp_M : ∀ j, (Pp j).M = L_p j)
    (hsm_Phi : ∀ v (hv : v ∈ T) j i' v' y',
      ((F_m v hv j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pm v hv j).Φ i' v' (π₁ j y'.1, y'.2))
    (hsp_Phi : ∀ j i' v' y',
      ((F_p j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pp j).Φ i' v' (π₁ j y'.1, y'.2))
    {δ_mass ε_clean : ℝ} (hδ : 0 < δ_mass)
    (hsplit_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))| ≤ ε_clean)
    (hsplit_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o
      (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
    StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
      hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y ps.R
      d_band r' θ := by
  refine stageRun_atTime_of_gain_fit facts P₀ ps hd_band S hS_wid
    (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
    τ b hb_ne res u hu_sig h_dvd h_log h_units h_budget h_input h_old h_gap h_fee e₀ e₁
    Pm Pp am ap
    (fun v hv j h => (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))
    (fun j h => (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))
    ?_ ?_ hδ hsplit_m hsplit_p hε' herr
  · intro v hv j h _
    exact split_gain_eq_cleanIncome (u j) (Pm v hv j) (am v hv j) (F_m v hv j)
      x_st D₁_s H_s (L_m v hv j) h (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsm_scale v hv j) (hsm_S v hv j) (hsm_c v hv j) (hsm_d v hv j) (hsm_M v hv j)
      (hsm_Phi v hv j)
  · intro j h _
    exact split_gain_eq_cleanIncome (u j) (Pp j) (ap j) (F_p j)
      x_st D₁_s H_s (L_p j) h (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsp_scale j) (hsp_S j) (hsp_c j) (hsp_d j) (hsp_M j)
      (hsp_Phi j)

omit [Algebra F K] [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois F E] in
theorem gridAtTimeWitness_of_pick
    (P₀ : Joint.Common E)
    (s₀ : GraphScale (Whole m k) (Whole m k))
    (bill : FinPlace E → ℝ)
    {radius C ξ ε' err w R : ℝ} {l G y k₁ : ℕ} {p : Option (Fin k₁) → Nat.Primes}
    (m₁ f₁ : ℕ) [NeZero m₁] (hsize : G * (m₁ + f₁) ≤ G ^ 4) (D₀ : ℝ)
    (width : Fin G → Fin f₁ → ℝ)
    (hr' : ∀ j : Fin G, ∀ i' : Fin f₁, 0 < width j i' ∧ width j i' ≤ (G : ℝ) / 2)
    (main : Fin G → Fin m₁ → Fin k₁ → ℝ)
    (fill : Fin G → Fin f₁ → Fin k₁ → ℝ)
    (β : Type) [Finite β]
    (Late : ∀ u : Fin (G * (m₁ + f₁)), ({ j // u < j } → ℝ) → ℝ → Prop)
    (hLate : ∀ u x', ∀ᶠ θ : ℝ in atTop, Late u x' θ)
    (δ : Fin G × Fin m₁ → β → Type) [∀ u z, Fintype (δ u z)]
    (d_band : ∀ u : Fin G × Fin m₁,
      ({ j // Erdos137.Calibration.Edge.candidate G m₁ f₁ u < j } → ℝ) →
        ∀ z : β, δ u z → Band)
    (part : ∀ u : Fin G × Fin m₁, ∀ z : β, δ u z → Parts X Y)
    (pick : ∀ x : Fin (G * (m₁ + f₁)) → ℝ,
      (∀ u v : Fin (G * (m₁ + f₁)), u < v → x u + D₀ ≤ x v) →
      (∀ u : Fin (G * (m₁ + f₁)), Late u (fun j => x j.1) (-x u)) →
      (∀ (j : Fin G) (u : Fin m₁) (l' : Fin k₁),
        Erdos137.PrimeSplit.Hits (Real.log (p (some l')).val) (eps G ^ 2)
          (x (Erdos137.Calibration.Edge.candidate G m₁ f₁ (j, u)) - main j u l')) →
      (∀ (j : Fin G) (u : Fin f₁) (l' : Fin k₁),
        Erdos137.PrimeSplit.Hits (Real.log (p (some l')).val) (eps G ^ 2)
          (x (Erdos137.Calibration.Edge.filler G m₁ f₁ (j, u)) - fill j u l')) →
      ∀ (s_g : Fin (G * (m₁ + f₁)) → ℕ)
        (J : Erdos137.Calibration.Edge.Grid G (Fin m₁) t)
        (Y₁ : Fin (G * (m₁ + f₁)) → Band),
        J.U = Finset.univ →
        J.shift = s_g ∘ ⇑(Erdos137.Calibration.Edge.candidate G m₁ f₁) →
        J.band = Y₁ ∘ ⇑(Erdos137.Calibration.Edge.candidate G m₁ f₁) →
        J.cover.hi = (p none).val * J.cover.lo →
        (∀ u : Fin (G * (m₁ + f₁)), Y₁ u ≤ J.cover) →
        (∀ u v : Fin (G * (m₁ + f₁)), u ≠ v → Disjoint (Y₁ u : Set ℝ) (Y₁ v : Set ℝ)) →
        (∀ u : Fin (G * (m₁ + f₁)),
          (Y₁ u).len = Erdos137.Calibration.Edge.table (fun _ _ => Real.log t) width u) →
        (∀ u : Fin (G * (m₁ + f₁)), (p none).val ^ s_g u * (Y₁ u).lo = Real.exp (x u)) →
        (∀ (j : Fin G) (u : Fin f₁),
          (p none).val ^ s_g (Erdos137.Calibration.Edge.filler G m₁ f₁ (j, u)) *
            (Y₁ (Erdos137.Calibration.Edge.filler G m₁ f₁ (j, u))).hi =
            Real.exp (x (Erdos137.Calibration.Edge.filler G m₁ f₁ (j, u)) + width j u)) →
        (∀ u : Fin G × Fin m₁,
          (p none).val ^ J.shift u * (J.band u).lo =
            Real.exp (x (Erdos137.Calibration.Edge.candidate G m₁ f₁ u))) →
        ∃ u z,
          StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
            hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y R
            (d_band u (fun j => x j.1) z) (part u z)
            (-x (Erdos137.Calibration.Edge.candidate G m₁ f₁ u))) :
    Nonempty (GridAtTimeWitness hr a q i A o (graphRows rows d H hi) P₀ s₀ T bill
      radius C ξ ε' err w l G y R k₁ p) :=
  ⟨⟨m₁, f₁, ‹NeZero m₁›, hsize, D₀, width, hr', main, fill, β, ‹Finite β›, Late, hLate,
    δ, fun _ _ => inferInstance, d_band, part, pick⟩⟩

theorem gridAtTimeBridge_of_witnesses
    (P₀ : Joint.Common E) (err : ℝ)
    (h_bridge : ∀ _facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T,
      let b₀ := fun j => (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E
      let idx := i ∘ belowPlace (algebraMap K E)
      let fl := mixedFlag a r hr (algebraMap K E q) idx
      let g := scheduled (topRoot (E := E) hr) a idx (2 * N) o
      let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
      let bill := fun v => D5.localBill b₀ rows d H hi o (fl v)
      let rows₀ := graphRows rows d H hi
      let pout := fun j => packet hζ 1 t (U j)
      let Δ₀ := discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X) pout
      ∃ k₁ : ℕ,
        ∀ (C₀ : ℝ) (b₀_grid : ℕ), 0 < C₀ →
          ∃ radius C : ℝ,
            ∀ (ξ ε' : ℝ), 0 < ξ → 0 < ε' →
              ∀ (w : ℝ), 1 ≤ w →
                ∀ ps : PaceSetup o T fl (2 * N) Δ₀ w, ∀ l : ℕ,
                  ∃ y : ℕ, ∃ᶠ G : ℕ in atTop,
                    ∃ p₀ : Nat.Primes, ∀ p : Option (Fin k₁) → Nat.Primes,
                      (∀ j : Option (Fin k₁),
                        p j ≠ p₀ ∧ Erdos137.PrimeSplit.Eligible E C₀ (p j) ∧
                          Erdos137.PrimeSplit.periodTarget G j < Real.log (p j).val ∧
                          Real.log (p j).val < Erdos137.PrimeSplit.periodTarget G j + 1 ∧
                          Carry.support T < (p j : ℕ)) →
                      Erdos137.PrimeSplit.CanPlace Finset.univ p (eps G ^ 2)
                        (Real.exp ((b₀_grid : ℝ) * Real.log G ^ 2)) →
                      4 ≤ G → eps G ^ 2 ≤ 1 → Real.log t ≤ (G : ℝ) / 2 →
                      (G : ℝ) ^ 6 ≤ Real.log (p none).val →
                      Nonempty (GridAtTimeWitness hr a q i A o rows₀ P₀ s₀ T bill
                        radius C ξ ε' err w l G y ps.R k₁ p)) :
    GridAtTimeBridge hr a q i hζ V U fee D A o rows d H hi P₀ T err :=
  fun facts => h_bridge facts

end AtTimeBridge

end

end Erdos137.FinalStage

#print axioms Erdos137.FinalStage.stageRunProgram
#print axioms Erdos137.FinalStage.stageRunProgram_aligned
#print axioms Erdos137.FinalStage.cleanIncome_concave
#print axioms Erdos137.FinalStage.select_clean_programs
#print axioms Erdos137.FinalStage.exists_mass_delta
#print axioms Erdos137.FinalStage.eventually_edge_transfer_le
#print axioms Erdos137.FinalStage.stageRun_cold_and_change_of_clean_fit
#print axioms Erdos137.FinalStage.stageRun_atTime_of_clean_fit
#print axioms Erdos137.FinalStage.eventually_clean_atTime_bounds
#print axioms Erdos137.FinalStage.stageRun_atTime_of_gain_fit
#print axioms Erdos137.FinalStage.stageRun_atTime_of_split_fit
#print axioms Erdos137.FinalStage.gridAtTimeWitness_of_pick
#print axioms Erdos137.FinalStage.gridAtTimeBridge_of_witnesses
