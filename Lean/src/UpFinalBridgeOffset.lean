import UpFinalBridgeScale
namespace Erdos137.FinalPlanSheet
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalPlan Erdos137.FinalStage Erdos137.FinalClose
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Z N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    {T : Finset (FinPlace E)} (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [DecidableEq (Whole m k)] [NeZero (rkCard (Whole m k) (2*N))]
    {e : Fin (rkCard (Whole m k) (2*N)) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))}
    {hz : Z+1=2^z} {T_kit : Finset (FinPlace E)} {C₀ D_min tol : ℝ}
    {p : Option (Fin (Fintype.card (Whole m k) + 1)) → Nat.Primes}
    (S : JointSetup A e z hz T T_kit C₀ R D_min tol 0 l 1 G g (G^2) p)
local notation "rk" => rkCard (Whole m k) (2*N)
local notation "r₂" => r₂Card (Whole m k) (2*N)
local notation "r₄" => r₄Card (Whole m k) (2*N)
local notation "Rws" => OtherWords (m := fun _ : Fin G => r₄)

theorem old_vol_bound (b : Numeric A G) (p' : Fin G) (word : Fin G → Fin r₄) (y : Parts X Z) :
    |sheetOldVol S.B p' word y / (Fintype.card Gal(E/ℚ):ℝ)| ≤ 4 * (G:ℝ)^2 := by
  let d := (Fintype.card Gal(E/ℚ):ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hG : (4:ℝ) ≤ G := by exact_mod_cast S.hG4
  have hsym (u : Gal(E/ℚ)) (s : Fin (Fintype.card (Whole m k) + 1)) :
      0 ≤ symVol A y u s ∧ symVol A y u s ≤ G :=
    ⟨symVol_nonneg _ _ _ _,(symVol_le_meshMaxVol _ _ _ _).trans b.mesh⟩
  let idx := Fin.last (Fintype.card (Whole m k))
  let f := fun u : Gal(E/ℚ) => ordinary S.B.p idx - symVol A y u idx
  have hbase (u : Gal(E/ℚ)) : |f u| ≤ G := by
    have hlo : 0 ≤ ordinary S.B.p idx :=
      Real.log_nonneg (by exact_mod_cast (S.B.p (some idx)).property.one_le)
    have hhi : ordinary S.B.p idx ≤ G := (S.hR_s idx).trans S.hRp_upper
    change |ordinary S.B.p idx - symVol A y u idx| ≤ G
    exact abs_le.mpr ⟨by linarith only [hlo,(hsym u idx).2],
      by linarith only [hhi,(hsym u idx).1]⟩
  have hsum (z : Gal(E/ℚ) → ℝ) (hz : ∀ u, |z u| ≤ 2 * G) :
      |∑ u, z u| ≤ d * (2*G) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (s := univ) fun u _ => hz u).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  unfold sheetOldVol
  apply (abs_add_le ..).trans
  have h₀ : |∑ u, f u| ≤ d * (2*G) := hsum f fun u => by linarith only [hbase u,hG]
  refine (add_le_add h₀ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (g := fun _ => d*(2*G)) fun r _ => ?_))).trans ?_
  · split
    · exact hsum _ fun u => (abs_add_le ..).trans (by
        rw [abs_of_nonneg (hsym u _).1]
        exact (add_le_add (hbase u) (hsym u _).2).trans_eq (two_mul _).symm)
    · rw [abs_zero]; positivity
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ d*(G:ℝ)),
      show 0 ≤ d*(G:ℝ) by positivity]

theorem offset_bound (b : Numeric A G) (p' : Fin G) (w : Rws p' S.u₀) (j : Whole m k)
    (y : Parts X Z) :
    Real.log G ≤ Up.offset hζ V fee D (rowWidth S p' w) (sheetOldVol S.B p' w.1) j y ∧
    Up.offset hζ V fee D (rowWidth S p' w) (sheetOldVol S.B p' w.1) j y ≤ (G:ℝ)^100 := by
  have hG : (4:ℝ) ≤ G := by exact_mod_cast S.hG4
  have hG₁ : (1:ℝ) ≤ G := by linarith only [hG]
  have hG₂ : (G:ℝ) ≤ (G:ℝ)^2 := by nlinarith only [hG]
  have hW := width_range S p' w
  have h₁ := portion_large hG (portion_pos y).le (b.large y) hW.1
  have h₂ := mul_le_mul (b.small y) hW.2 ((by positivity : 0 ≤ (G:ℝ)^39).trans hW.1) (by positivity)
  have h₃ := abs_le.mp (b.center j y)
  have h₄ := abs_le.mp (old_vol_bound S b p' w.1 y)
  have h₅ := pow_le_pow_right₀ hG₁ (by decide : 2 ≤ 42)
  have h₆ := pow_le_pow_right₀ hG₁ (by decide : 44 ≤ 100)
  have h₇ := mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ (G:ℝ)^2 by nlinarith only [hG])
    (by positivity : 0 ≤ (G:ℝ)^42)
  have h₈ := Real.log_le_sub_one_of_pos (show 0 < (G:ℝ) by linarith only [hG])
  unfold Up.offset at h₃ ⊢
  simp only [add_div,zero_div] at h₃ ⊢
  constructor
  · nlinarith only [h₈,h₄.1,h₃.1,h₁,hG,hG₂]
  · nlinarith only [h₄.2,h₃.2,h₂,hG₂,h₅,h₆,h₇,hG]

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.old_vol_bound
#print axioms Erdos137.FinalPlanSheet.offset_bound
