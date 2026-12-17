import UpFinalBridgeMean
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
open Erdos137.Calibration.Edge.Joint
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

private theorem move_average {ι : Type} [Fintype ι] [Nonempty ι] {c : ℝ}
    (f g h : ι → ℝ) (hf : |(𝔼 j, g j) - (𝔼 j, h j)| ≤ c)
    (hd : ∀ j, |f j - g j| ≤ c) : |(𝔼 j, f j) - (𝔼 j, h j)| ≤ 2*c := by
  rw [two_mul]
  apply (abs_sub_le _ (𝔼 j, g j) _).trans
  refine add_le_add ?_ hf
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun j _ => hd j)

variable (P : GridPassEnv S.B) (W : WindowPrice.System E) (Q : JointSelection S P W)
attribute [local instance] Erdos137.Relative.Joint.allProfiles Erdos137.Calibration.pageFintype

/-- Pass from the selected polar gain to the sheet's actual physical bill.
The loss is exactly the price of the additional inverse-grid width. -/
theorem split_fit
    (hshift : ((rk+rk:ℕ):ℝ) * R * (Module.finrank ℚ E * ((G:ℝ)^(-1:ℤ))) ≤ tol)
    (L' : Factor E r₂)
    (hL : IsUnit L' ∧
      (∀ (τ_e : E →ₐ[ℚ] ℂ) j l, ‖τ_e (L' j l : E)‖ ≤ Real.exp ((2*(G:ℝ))^2)))
    (h : Fin r₂ → ℝ) (hh : h ∈ orderedBox r₂ R) :
    letI := Q.inst_b
    letI := Q.inst_r₂
    letI := Q.inst_r₄
    |(𝔼 j : Fin (G^2+1),
      physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2*N) (Whole m k))
        (fun j' => A.orders j' τ' x'))
        (Fintype.card (Parts X Z))
        (baseSizes E (Coordinates (2*N) (Whole m k))
          (fun j' => (packet hζ 1 t (V j')).B / Erdos364.Stability.degree E))
        (Real.exp (-S.D₀_res)) (Module.finrank ℚ E * ((𝔼 w, rowWidth S Q.p_sel w) -
          Real.log (S.k_sel j))) e L' h) -
      (𝔼 j : Fin (G^2+1), ((Q.V₁ Q.i_sel).split S.hΔ₀_nn).gain W Q.x_st S.D₁ S.H_sel L' h j)| ≤ 2*tol := by
  letI := Q.inst_b
  letI := Q.inst_r₂
  letI := Q.inst_r₄
  have hbox : h ∈ orderedBox r₂ S.H_sel :=
    ⟨hh.1,fun i => ⟨(hh.2 i).1,(hh.2 i).2.trans (le_max_right _ _)⟩⟩
  refine move_average _ _ _ (Q.hgain_fit L' hL h hbox) ?_
  intro j
  rw [mean_rate S P W Q]
  refine (abs_physicalBill_sub_B_le (N := Fintype.card (Parts X Z)) A.m
    (fun τ' x' => graphOrder (N := Coordinates (2*N) (Whole m k)) (fun j' => A.orders j' τ' x'))
    (baseSizes E (Coordinates (2*N) (Whole m k))
      (fun j' => (packet hζ 1 t (V j')).B / Erdos364.Stability.degree E))
    (Real.exp (-S.D₀_res)) (_ + _) ((S.Cf P).offset Q.p_sel (S.k_sel j)) e L' hh).trans ?_
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact hshift

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.split_fit
