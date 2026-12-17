import UpFinalPlanGrid
import UpFinalSheetHelpers

namespace Erdos137.FinalPlanSheet
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalPlan Erdos137.FinalStage Erdos137.FinalClose
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Z N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    (T : Finset (FinPlace E)) (bill : FinPlace E → ℝ)
    {radius C ξ ε' err w R : ℝ} {l G y : ℕ}
    {m₁ n_kit D_alloc : ℕ} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A (2*N) G m₁ n_kit C_alloc C₀ D_alloc T_supp)

local notation "fc" => fillerCount A B.a_yg
local notation "NN" => G * (m₁ + fc)
local notation "ix" => Erdos137.Calibration.Edge.candidate G m₁ fc
local notation "goalAt" => StageRun.atTime (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L P₀ s₀ T bill radius C ξ ε' err w l G y R

/-- Schedule the old bands independently of the chosen action, set a fee
threshold for every possible later history, and build the actual pass
environment once the grid positions have been fixed. -/
theorem witness_of_grid
    (hsize : NN ≤ G ^ 4)
    (hr' : ∀ j i', 0 < B.fillWidth j i' ∧ B.fillWidth j i' ≤ (G : ℝ) / 2)
    (hcount : Fintype.card ((↥A.m.s ⊕ Unit) × Parts X Z) ≤ G)
    (width : Fin NN → ℝ) (hpos : ∀ u, 0 < width u)
    (hwidth : ∀ u, width u ≤ (G:ℝ)/2)
    (budget : ∀ u : Fin NN, ({j // u < j} → ℝ) → ℝ)
    (bound : ℝ) (hbound : 0 < bound)
    (ready : ∀ P : GridPassEnv B,
      (∀ u, exp (P.x_pos u) * max (budget u (fun j => P.x_pos j.1)) 0 ≤ bound) →
      (∀ u : Fin G × Fin m₁,
        let H : Past.Index A.m (ix u) X Z → Band :=
          Past.old A.m (ix u) (fun j => P.x_pos j.1) width hpos
        (∑ b, (H b).len) + Fintype.card (Past.Index A.m (ix u) X Z) * (log t + 3) ≤ (G:ℝ)^80) →
      ∃ u : Fin G × Fin m₁,
        goalAt
          (Past.old A.m (ix u) (fun j => P.x_pos j.1) width hpos : Past.Index A.m (ix u) X Z → Band)
          (fun b => b.2.2) (-P.x_pos (ix u))) :
    Nonempty (GridAtTimeWitness hr a q i A o L P₀ s₀ T bill radius C ξ ε' err w l G y R
      (Fintype.card (Whole m k)+1) B.p) := by
  let late := fun u x θ => exp (-θ) * max (budget u x) 0 ≤ bound
  have hl (u) (x) : ∀ᶠ θ in atTop, late u x θ := by
    have h := eventually_exp_neg_mul_le (F_max := budget u x)
      (scale := bound) (err := 4) hbound (by norm_num)
    simpa [late] using h
  refine ⟨⟨m₁,fc,B.hm₁,hsize,8*(G:ℝ),B.fillWidth,hr',(fun _ _ _ => 0),B.fillReq,
    Unit,inferInstance,late,hl,(fun u _ => Past.Index A.m (ix u) X Z),
    fun _ _ => inferInstance,(fun u x _ => Past.old A.m (ix u) x width hpos),
    (fun _ _ b => b.2.2),?_⟩⟩
  intro x hgap hlate hm hf s J Y hU hs hJ hcov hb hd hlen hx _ hJx
  let P : GridPassEnv B := {
    x_pos := x, s_g := s, J₀ := J, Y₁ := Y, hgap_x := hgap
    hm_hits := by
      intro r z j
      obtain ⟨d,hh⟩ := hm r z j
      simp only [sub_zero] at hh
      exact ⟨d,hh.trans B.h_eps10⟩
    hf_hits := by
      intro r z j
      obtain ⟨d,hh⟩ := hf r z j
      exact ⟨d,hh.trans B.h_eps10⟩
    hJ_U := hU, hJ_shift := hs, hJ_band := hJ, hJ_cover := hcov
    hY_bound := hb, hY_apart := hd, hY_pos := hx, hJ_pos := hJx
    hY_len := by
      intro r z
      rw [hlen, filler_at]
      rfl }
  have ht : log t ≤ (G:ℝ)/2 := by linarith only [B.hT,B.hord 0,Nat.cast_nonneg (α:=ℝ) G]
  obtain ⟨u,hu⟩ := ready P (fun u => by simpa [late,P] using hlate u)
    (fun u => Past.capacity A.m (ix u) (fun j => P.x_pos j.1) width hpos
       B.hG hsize hcount ht hwidth)
  exact ⟨u,(),hu⟩
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.witness_of_grid
