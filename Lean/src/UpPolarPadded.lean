import UpPolarRearLe
import UpPolarDualBill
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


open Matrix
namespace RowProgram
variable (P : RowProgram K A B n I) (S : Test K A) (T : Test K B)

def both (i : I) (a : Fin (n+n) → 𝓞 K) : X × Y → 𝓞 K :=
  firstOf (P.Φ i) Y (fun j => a (finSumFinEquiv (Sum.inl j))) +
  lastOf (P.Ψ i) X (fun j => a (finSumFinEquiv (Sum.inr j)))

theorem both_typed (i : I) (a) : (A.prod B).Typed (P.c i).I (P.both i a) :=
  fun _ _ h => congrArg₂ (· + ·) ((P.active i _).mono (P.c i).le h.1)
    ((P.spare i _).mono (P.c i).le h.2)

theorem first_half (i : I) (j : Fin n) :
    P.both i (dual P.Q P.M (dualOrder n (.inl j))) =
      coupleRows (firstOf (P.Φ i) Y) (lastOf (P.Ψ i) X) (P.Q*P.M) j := by
  simp only [both,dual,submatrix_apply,Equiv.symm_apply_apply,Reverse.complete,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,coupleRows]
  have he : (1 : Matrix (Fin n) (Fin n) (𝓞 K)) j = basis j := by
    ext l; simp [one_apply,basis,Pi.single_apply,eq_comm]
  rw [he]

theorem second_half (i : I) (j : Fin n) :
    P.both i (dual P.Q P.M (dualOrder n (.inr j))) = firstOf (P.Φ i) Y (basis j) := by
  have he : (1 : Matrix (Fin n) (Fin n) (𝓞 K)) j = basis j := by
    ext l; simp [one_apply,basis,Pi.single_apply,eq_comm]
  simp only [both,dual,submatrix_apply,Equiv.symm_apply_apply,Reverse.complete,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,he]
  change _ + lastOf (P.Ψ i) X 0 = _
  rw [map_zero,add_zero]

def padded :=
  pairedTest S T + rowTest P.c (fun i j => P.both i (dual P.Q P.M j))
    (fun i _ => P.both_typed i _) (fun i j => P.d i +
      opposite (fun l : Fin n => P.r (l.val+1)) (P.r 0) j)

theorem completed_le [Profiles] (W : WindowPrice.System K) :
    W.C.cost (P.completed S T) ≤ W.C.cost (P.padded S T) := by
  refine W.C_transfer.cost_le fun L => ?_
  unfold completed padded
  rw [Test.read_add,Test.read_add,Test.read_add,read_rows,read_rows_left,read_rows]
  refine sup_le (sup_le le_sup_left (Finset.sup_le fun i hi => ?_))
    (Finset.sup_le fun i hi => ?_)
  · apply le_sup_of_le_right
    refine le_trans ?_ (le_sup hi)
    refine Finset.sup_le fun j _ => ?_
    refine le_trans ?_ (le_sup (mem_univ (dualOrder n (Sum.inl j))))
    simp only [opposite,Equiv.symm_apply_apply,Sum.elim_inl,first_half,back,le_refl]
  apply le_sup_of_le_right
  refine le_trans ?_ (le_sup hi)
  refine Finset.sup_le fun j _ => ?_
  refine le_trans ?_ (le_sup (mem_univ (dualOrder n (Sum.inr j))))
  simp only [opposite,Equiv.symm_apply_apply,Sum.elim_inr,second_half,add_zero]
  exact le_rfl

end RowProgram
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.completed_le
