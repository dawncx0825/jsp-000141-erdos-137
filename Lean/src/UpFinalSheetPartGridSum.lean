import UpFinalSheetPartCoord
import UpFinalSheetPartSignals
set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000

set_option maxRecDepth 4096
namespace MarkSum
variable {R : Type} [AddCommMonoid R]
variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ (batch G) C_alloc C₀ D_alloc T_supp)
    (P : GridPassEnv B)
    {p : Fin G} {a : History G (Fin m₁)} (hf : Filled p.val a) (z : Fin m₁)
    (v : Fin (r₄Card J_sym n_coord))
    (U₀ : Signals J_sym E X Z G) (C : Catalog.Blueprint U₀)
    (w : U₀.J → OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p v)
    (f : U₀.J × J_sym → Parts X Z × Fin (batch G) → Gal(E/ℚ) → Band → R)
    [Nonempty (Parts X Z)]
    (hκ : U₀.κ = Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (p,z))))

set_option quotPrecheck false
local notation "Sh" => Catalog.gridSheet B hf z v (fun j => P.x_pos j.1) U₀ C w
local notation "K₀" => Fin (Calendar.batch G)
local notation "J₀" => MarkIndex U₀.J J_sym X Z
local notation "N₀" => Nominal U₀ hζ V U fee D_leaf A
local notation "F₀" => fun j : MarkIndex U₀.J J_sym X Z =>
  OldFiberTag B p v (w j.1) j.2.1 j.2.2

def entry (x : (Sh).ids) :=
  f (((Sh).key x).1,((Sh).key x).2.1) (((Sh).key x).2.2,(Sh).tier x) ((Sh).act x) (padded G ((Sh).core x))

def seqAt (j : U₀.J × J_sym) := coordSeq P.jointPasses (Function.update a p (some z))
  (liveWord B.e_rk p v (w j.1) j.2)

theorem seqAt_value (j : U₀.J × J_sym) :
    value (f j) (seqAt B P (a := a) z v U₀ w j) =
      ∑ y : Parts X Z, ∑ u : K₀,
        ((∑ b : OldFiberTag B p v (w j.1) j.2 y,
          oldValue B P (f j) hf z v (w j.1) j.2 y u b) +
          ∑ l : A.m.Marked ((D_leaf j.2).V y), activeValue B P (f j) p z y u l.1 l.2.1) := by
  refine coordValue B P (f j) hf z v (w j.1) j.2 _ ?_ ?_
  · intro r hr
    simp [liveWord, plainWords, Function.update_of_ne hr.ne]
  · unfold liveWord
    rw [plain_at]
    exact symOf_live_eq _ _ _ (Equiv.apply_symm_apply _ _)

include hκ in
theorem gridValue :
    (∑ x : (Sh).ids, entry B P hf z v U₀ C w f x) =
      ∑ j : U₀.J × J_sym, value (f j) (seqAt B P (a := a) z v U₀ w j) := by
  simp_rw [seqAt_value B P hf z v U₀ w f]
  change (∑ x : Catalog.Entries J₀ K₀ F₀ N₀, entry B P hf z v U₀ C w f x) = _
  erw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => ?_)
  change f (a,i) (y,u) b.1 (padded G (nominalBand U₀ hζ V U fee D_leaf A (a,i,y) b)) = _
  unfold activeValue nominalBand
  apply congrArg (f (a,i) (y,u) b.1)
  apply congrArg (padded G)
  ext <;> simp only [Band.lo_scale,Band.hi_scale,hκ,Up.factor]

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.gridValue
