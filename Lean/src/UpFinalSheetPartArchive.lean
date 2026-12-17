import UpFinalSheetPartGridSum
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
local notation "idx" => Parts X Z × Fin (batch G)

def markFun (j : U₀.J × J_sym) (yu : idx) (g : Gal(E/ℚ)) (d : Band) : Test E U₀.env :=
  Prior.mark (((U₀.C (j.1,j.2,yu.1)).typed yu.2).post (fun y => g • y)) d U₀.H

def priceFun (j : U₀.J × J_sym) (yu : idx) (_g : Gal(E/ℚ)) (d : Band) : ℝ :=
  ((U₀.C (j.1,j.2,yu.1)).I yu.2).mass * U₀.H * d.len

include hκ in
theorem gridArchive : Track.archive (Sh).track =
    ∑ j : U₀.J × J_sym, value (markFun U₀ j) (seqAt B P (a:=a) z v U₀ w j) :=
  gridValue B P hf z v U₀ C w (markFun U₀) hκ

include hκ in
theorem gridCost : archivedCost (Sh).track univ =
    ∑ j : U₀.J × J_sym, value (priceFun U₀ j) (seqAt B P (a:=a) z v U₀ w j) :=
  gridValue B P hf z v U₀ C w (priceFun U₀) hκ

section
variable {K ι P₀ Q : Type} [Field K] [NumberField K] [Fintype ι]
    {s : ι → Sector} {t : ℝ} {n : ℕ} {p₀ : Q → P₀ → Fin n → ι}
    (u : Tape K ι s t) [IsEmpty u.U] (d : List (Pass K ι p₀ t))

theorem archive_of_empty : (Output.play u d).marks =
    value (fun j g b => Prior.mark (((Output.play u d).typed j).post (fun y => g • y)) b t) d := by
  unfold Tape.marks value
  rw [← Equiv.sum_comp (emptyPlayTagsEquiv u d)]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := emptyPlayTagsEquiv_specs u d b
  rw [← h₁,← h₂,← h₃,h₄]

theorem capacity_of_empty :
    Alphabet.capacity s (Output.play u d).key (Output.play u d).bands (Output.play u d).top =
    value (fun j _ b => (s j).mass * t * b.len) d := by
  unfold Alphabet.capacity value
  rw [← Equiv.sum_comp (emptyPlayTagsEquiv u d)]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h₁,_,h₃,h₄⟩ := emptyPlayTagsEquiv_specs u d b
  rw [h₁,h₃,h₄]

end
end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.gridArchive
#print axioms Erdos137.FinalSheetAssembly.MarkSum.gridCost
#print axioms Erdos137.FinalSheetAssembly.MarkSum.archive_of_empty
#print axioms Erdos137.FinalSheetAssembly.MarkSum.capacity_of_empty
