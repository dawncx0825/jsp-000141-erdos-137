import UpFinalBridgeSelected

namespace Erdos137.FinalPlanSheet
open Erdos137.FinalPlan Erdos137.FinalClose
open NumberField Module Filter Finset Real
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.Calibration.Edge
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators Topology

noncomputable section


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def HasSetup : Prop := ∀ {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf)
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    [NeZero (rkCard J_sym n_coord)]
    (hX : 2 ≤ X) (ht1 : 1 < t) (z_pow : ℕ) (hz_eq : Z + 1 = 2 ^ z_pow)
    (T : Finset (FinPlace E)) {C₀ H_req : ℝ} (D₀_req : ℝ) {ε_clean : ℝ}
    (hC₀ : 0 < C₀) (hH_req : 0 ≤ H_req) (hε_clean : 0 < ε_clean)
    (b_start l_step a_step : ℕ)
    (τ_fn : ℕ → ℕ) (hτ : ∀ᶠ G : ℕ in atTop, (τ_fn G : ℝ) ≤ (G : ℝ) ^ 38),
    ∃ T_kit : Finset (FinPlace E),
      T ⊆ T_kit ∧ Carry.Closed T_kit ∧ Carry.support T ∣ Carry.support T_kit ∧
      2 ≤ Carry.support T_kit ∧
      ∀ᶠ g : ℕ in atTop,
        let G := g ^ 8
        ∃ p₀ : Nat.Primes, ∀ p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes,
          (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
            periodTarget G j < Real.log (p j).val ∧
            Real.log (p j).val < periodTarget G j + 1 ∧
            Carry.support T < (p j).val) →
          Nonempty (JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean
            b_start l_step a_step G g (τ_fn G) p)

def HasSelection : Prop := ∀ {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf}
    {e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)}
    {z_pow : ℕ} {hz_eq : Z + 1 = 2 ^ z_pow}
    [NeZero (rkCard J_sym n_coord)]
    {T T_kit : Finset (FinPlace E)}
    {C₀ H_req D₀_req ε_clean : ℝ}
    {b_start l_step a_step G g τ : ℕ}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p)
    (P : GridPassEnv S.B) (W : WindowPrice.System E),
    Nonempty (JointSelection S P W)

/-- The remaining construction is at one grid, after a genuine simultaneous
polar selection. No premise here asks for a family of selections or for
a supply of primes. -/
def MakeSheets : Prop :=
  ∀ {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X M Z N : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
    (leaves : ∀ j, LeafData hζ t X Z (V j) (fee j))
    (A : Arrangement hζ V U fee leaves) (o : Option (Whole m k) → ℕ)
    (rows : Whole m k → Coordinates (2 * N) (Whole m k) → E)
    (d : Whole m k → ℕ)
    (H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c))
    (P₀ : Joint.Common E) (T : Finset (FinPlace E)) (err : ℝ) (z : ℕ), 
  M.Prime → IntermediateField.adjoin K ({ζ} : Set E) = ⊤ → Erdos137.Up.good K M →
  9 ≤ X → 0 < 2 * N → 0 < z → ∀ hz : Z+1 = 2^z, 32*N ≤ Z →
  (∀ j, 0 < d j) → 0 < err →
  StageOuterFacts hr a q i hζ V U fee leaves A o rows d H hi T →
  let b₀ := fun j => (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E
  let idx := i ∘ belowPlace (algebraMap K E)
  let fl := mixedFlag a r hr (algebraMap K E q) idx
  let g := scheduled (topRoot (E := E) hr) a idx (2 * N) o
  let s₀ := g.scale (fun w => rawGraph w b₀ rows d H) d 1
  let bill := fun v => D5.localBill b₀ rows d H hi o (fl v)
  let rows₀ := graphRows rows d H hi
  let pout := fun j => packet hζ 1 t (U j)
  let Δ₀ := discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X) pout

  let k₁ := Fintype.card (Whole m k) + 1
  let n := rkCard (Whole m k) (2*N)
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ,
    ∀ (ξ ε' : ℝ), 0 < ξ → 0 < ε' →
    ∀ (w : ℝ), 1 ≤ w → ∀ ps : PaceSetup o T fl (2 * N) Δ₀ w,
    ∀ (l : ℕ) (D_min tolerance : ℝ), 0 < tolerance →
    ∀ T_kit : Finset (FinPlace E), T ⊆ T_kit → Carry.Closed T_kit →
    ∀ᶠ g : ℕ in atTop,
      let G := g^8
      Control A T l n G D_min ps.R ξ ε' err tolerance →
      ∀ p : Option (Fin k₁) → Nat.Primes,
      ∀ e : Fin n ≃ (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
        ⊕ Coordinates (2*N) (Whole m k)),
      ∀ [NeZero n] (S : JointSetup A e z hz T T_kit C₀ ps.R D_min tolerance 0 l 1 G g (G^2) p),
      PerSetup hr a q i o rows₀ P₀ s₀ T bill S C ξ ε' err w

theorem fixed_of_sheets (setup : HasSetup) (selection : HasSelection) (h : MakeSheets) : FixedRows := by
  intro F K E _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr a q i X M Z N _ ζ hζ t α _ m k
    V U fee leaves A o rows d H hi P₀ T err z hm hg hu hX hN hz hpow hZ hd herr facts
    b₀ idx fl sched s₀ bill rows₀ pout Δ₀ k₁ n C₀ hc
  obtain ⟨C,hC⟩ := h hr a q i hζ V U fee leaves A o rows d H hi P₀ T err z
    hm hg hu hX hN hz hpow hZ hd herr facts C₀ hc
  refine ⟨C,?_⟩
  intro ξ ε' hξ hε w hw ps l D_min tol htol
  let e : Fin n ≃ (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕
      Coordinates (2*N) (Whole m k)) := (Fintype.equivFin _).symm
  letI : NeZero (rkCard (Whole m k) (2*N)) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨T_kit,hsub,hclosed,_,_,supply⟩ :=
    setup A e (by omega) facts.ht1 z hpow T D_min
      hc ps.hR_nn htol 0 l 1 (fun G => G^2) period_limit
  filter_upwards [supply,hC ξ ε' hξ hε w hw ps l D_min tol htol T_kit hsub hclosed]
    with g hs he G control
  obtain ⟨p₀,hp⟩ := hs
  refine ⟨p₀,?_⟩
  intro p hp'
  obtain ⟨S⟩ := hp p hp'
  exact witness_of_selection hr a q i o rows₀ P₀ s₀ T bill S control.count
    (fun P => selection S P P₀.P) (he control p e S)

theorem grid_of_sheets (setup : HasSetup) (selection : HasSelection) (h : MakeSheets) : GlobalGridBridge :=
  grid_of_fixed (fixed_of_sheets setup selection h)

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.fixed_of_sheets
#print axioms Erdos137.FinalPlanSheet.grid_of_sheets
