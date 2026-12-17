import UpFinalBridgeRates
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
/-- The fixed-row problem. Costs use one radius and a single a priori
budget coefficient. The control inequalities are obtained below rather
than imposed on the input. -/
def FixedRows : Prop :=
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
  9 ≤ X → 0 < 2 * N → 0 < z → Z + 1 = 2^z → 32*N ≤ Z →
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
    ∀ᶠ g : ℕ in atTop,
      let G := g^8
      Control A T l n G D_min ps.R ξ ε' err tolerance →
      ∃ p₀ : Nat.Primes, ∀ p : Option (Fin k₁) → Nat.Primes,
        (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
          periodTarget G j < log (p j).val ∧ log (p j).val < periodTarget G j + 1 ∧
          Carry.support T < (p j).val) →
        Nonempty (GridAtTimeWitness hr a q i A o rows₀ P₀ s₀ T bill 1 C ξ ε' err w l G 100 ps.R k₁ p)

theorem grid_of_fixed (h : FixedRows) : GlobalGridBridge := by
  intro F K _ _ _ _ _ _ _ _ _ r hr hF a q i s hs hf stable X hX ε hε c _ E _ _ _ _ _ _ _ _
    ζ hζ hg instClusters u y C act k b z Z w hk hn hz hdz hlz hw p Q hQ t ht n S P R W leaves
  filter_upwards with lrow d H hd hi P₀ A err herr T hBT hCT hT facts
  let o := Frame.sequence (hu := topRoot (E := E) hr) P
  have fixed := h hr a q i hζ R W S.leaf leaves A o (Frame.rows P lrow) d H hi P₀ T err z
    c.prime hg c.unramified hX hn hz hdz hlz hd herr facts
  refine ⟨Fintype.card (Frame.Inputs C c.r n k) + 1, ?_⟩
  intro C₀ _ hC
  obtain ⟨B,ready⟩ := fixed C₀ hC
  refine ⟨1,B,?_⟩
  intro ξ ε' hξ hε' w' hw' ps l
  refine ⟨100,?_⟩
  obtain ⟨D_min,tol,hpos,hctrl⟩ :=
    control_limit A T hT l (rkCard (Frame.Inputs C c.r n k) n) ps.R hξ hε' herr
  have hready := ready ξ ε' hξ hε' w' hw' ps l D_min tol hpos
  have hgrow : Tendsto (fun g : ℕ => g^8) atTop atTop := tendsto_pow_atTop (by decide)
  rw [Filter.frequently_atTop]
  intro L
  obtain ⟨g,hg',hL,hctl⟩ :=
    (hready.and ((hgrow.eventually (eventually_ge_atTop L)).and (hgrow.eventually hctrl))).exists
  obtain ⟨p₀,hp⟩ := hg' hctl
  exact ⟨g^8,hL,p₀,fun p hp' _ _ _ _ _ => hp p hp'⟩

theorem negative_of_fixed (h : FixedRows) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Finset.Ioc n (n+k), x) :=
  negative_of_gridBridge (grid_of_fixed h)
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.grid_of_fixed
#print axioms Erdos137.FinalPlanSheet.negative_of_fixed
