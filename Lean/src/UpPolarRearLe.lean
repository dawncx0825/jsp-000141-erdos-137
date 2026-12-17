import UpPolarProgram
import UpPolarCompleteSpare
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus NumberField Finset Filter Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical BigOperators
noncomputable section
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    [Finite Y] [Nonempty Y] {B : Env Y} {n : ℕ} {I : Type} [Fintype I]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)


theorem add_pairs {Z : Type*} [SemilatticeSup Z] [OrderBot Z]
    (t : Z) (f g h : I → Z)
    (hc : ∀ i, f i ⊔ g i ≤ f i ⊔ h i) :
    t ⊔ univ.sup f ⊔ univ.sup g ≤ t ⊔ univ.sup f ⊔ univ.sup h := by
  refine sup_le le_sup_left (Finset.sup_le fun i hi => ?_)
  exact le_sup_right.trans ((hc i).trans (sup_le
    ((le_sup (f:=f) hi).trans (le_sup_right.trans le_sup_left))
    ((le_sup (f:=h) hi).trans le_sup_right)))

namespace RowProgram
variable (P : RowProgram K A B n I) (S : Test K A) (T : Test K B)
def completed :=
  pairedTest S T +
    rowTest P.c (fun i => coupleRows (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) (P.Q*P.M))
      (fun i => pair_typed _ _ _ (first_typed (P.active i) B) (last_typed (P.spare i) A))
      (fun i => back (P.d i) P.r) +
    (rowTest P.c (fun i j => P.Φ i (basis j))
      (fun i _ => (P.active i _).mono (P.c i).le) (fun i _ => P.d i)).pull (Env.local_fst (B:=B))



theorem reverse_le [Profiles] (W : WindowPrice.System K) {H : ℝ}
    (hd : ∀ i, DepthRange (P.d i) H P.r) :
    W.C.cost (P.reverse S T) ≤ W.C.cost (P.completed S T) := by
  refine W.C_transfer.cost_le fun L => ?_
  unfold reverse completed
  simp only [Test.read_add,read_rows,read_rows_left,read_rows_right]
  exact add_pairs _ _ _ _ fun i =>
    complete_spare (P.Q*P.M) (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) (hd i)
      (first_typed (P.active i) B) (last_typed (P.spare i) A)

end RowProgram
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.reverse_le
