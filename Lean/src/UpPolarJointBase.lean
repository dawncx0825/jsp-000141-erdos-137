import UpPolarRearAverage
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

/-- The two arrays give one linear observation on the doubled alphabet. -/
def jointMap (i : I) : (Fin (n+n) → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K) where
  toFun := P.both i
  map_add' a b := by
    let f := fun a : Fin (n+n) → 𝓞 K => fun j : Fin n => a (finSumFinEquiv (Sum.inl j))
    let g := fun a : Fin (n+n) → 𝓞 K => fun j : Fin n => a (finSumFinEquiv (Sum.inr j))
    change firstOf (P.Φ i) Y (f a + f b) + lastOf (P.Ψ i) X (g a + g b) =
      (firstOf (P.Φ i) Y (f a) + lastOf (P.Ψ i) X (g a)) +
      (firstOf (P.Φ i) Y (f b) + lastOf (P.Ψ i) X (g b))
    rw [map_add,map_add,add_add_add_comm]
  map_smul' a b := by
    let f := fun j : Fin n => b (finSumFinEquiv (Sum.inl j))
    let g := fun j : Fin n => b (finSumFinEquiv (Sum.inr j))
    change firstOf (P.Φ i) Y (a • f) + lastOf (P.Ψ i) X (a • g) =
      a • (firstOf (P.Φ i) Y f + lastOf (P.Ψ i) X g)
    rw [map_smul,map_smul,smul_add]

theorem joint_typed (i : I) (a) : (A.prod B).Typed (P.c i).J (P.jointMap i a) :=
  fun _ _ h => congrArg₂ (· + ·) (P.active i _ h.1) (P.spare i _ h.2)

theorem basis_left (i : I) (j : Fin n) :
    P.both i (basis (finSumFinEquiv (.inl j) : Fin (n+n))) =
      firstOf (P.Φ i) Y (basis j) := by
  unfold both
  have h0 : (fun l : Fin n => basis (K:=K) (finSumFinEquiv (.inl j) : Fin (n+n))
      (finSumFinEquiv (.inl l))) = basis j := by
    funext l
    simp [basis,Pi.single_apply]
  have h1 : (fun l : Fin n => basis (K:=K) (finSumFinEquiv (.inl j) : Fin (n+n))
      (finSumFinEquiv (.inr l))) = 0 := by
    funext l
    apply Pi.single_eq_of_ne
    intro h
    cases finSumFinEquiv.injective h
  rw [h0,h1,map_zero,add_zero]

theorem basis_right (i : I) (j : Fin n) :
    P.both i (basis (finSumFinEquiv (.inr j) : Fin (n+n))) =
      lastOf (P.Ψ i) X (basis j) := by
  unfold both
  have h0 : (fun l : Fin n => basis (K:=K) (finSumFinEquiv (.inr j) : Fin (n+n))
      (finSumFinEquiv (.inl l))) = 0 := by
    funext l
    apply Pi.single_eq_of_ne
    intro h
    cases finSumFinEquiv.injective h
  have h1 : (fun l : Fin n => basis (K:=K) (finSumFinEquiv (.inr j) : Fin (n+n))
      (finSumFinEquiv (.inr l))) = basis j := by
    funext l
    simp [basis,Pi.single_apply]
  rw [h0,h1,map_zero,zero_add]

def leftBase := S + rowTest P.c (fun i j => P.Φ i (basis j))
  (fun i _ => (P.active i _).mono (P.c i).le) (fun i _ => P.d i)

def jointBase := pairedTest S T + rowTest P.c (fun i (j : Fin (n+n)) => P.both i (basis j))
  (fun i _ => P.both_typed i _) (fun i _ => P.d i)

theorem jointBase_pair :
    P.jointBase S T = pairedTest (P.leftBase S) (P.yTest T 0) := by
  unfold jointBase pairedTest leftBase yTest rowTest
  rw [map_add,map_add,add_add_add_comm (Test.pull _ S) _ (Test.pull _ T)]
  apply congrArg (pairedTest S T + ·)
  simp only [map_sum,← sum_add_distrib,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type]
  simp only [Test.tap,Test.pull_run,Cmd.pull]
  rw [sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun t => Test.run (.tap t) (P.d i)) (Tap.ext rfl (P.basis_left i j) rfl)
  · refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun t => Test.run (.tap t) (P.d i)) (Tap.ext rfl (P.basis_right i j) rfl)

theorem jointBase_cost [Profiles] (W : WindowPrice.System K) :
    W.C.cost (P.jointBase S T) = W.C.cost (P.leftBase S) + W.C.cost (P.yTest T 0) := by
  rw [jointBase_pair,paired_cost]

/-- The reference cost includes both baseline row tests. -/
theorem rear_loss_joint [Profiles] (W : WindowPrice.System K)
    {a top : ℝ} (ha : 0 < a) (hd : ∀ i, DepthRange (P.d i) top P.r)
    (h : Fin n → ℝ) (H : ℝ) (U : (K →+* ℂ) → Fin n → ℝ)
    (J : Fin (n+n) → ℝ) (Q : Fin n → ℝ) (b τ : ℝ)
    (hb : mainBill (opposite h H) (rowRate (dual P.Q P.M) (fun σ => doubled (U σ)) b) J ≤
      rearBill H h (rowRate P.M U b) Q + τ) :
    W.C.cost (P.reverse S T)/a - (W.C.cost (P.leftBase S)/a + W.C.cost (P.yTest T 0)/a) -
      rearBill H h (rowRate P.M U b) Q ≤
    (W.C.cost (P.padded S T)/a - W.C.cost (P.jointBase S T)/a -
      mainBill (opposite h H) (rowRate (dual P.Q P.M) (fun σ => doubled (U σ)) b) J) + τ := by
  have hcost := div_le_div_of_nonneg_right
    ((P.reverse_le S T W hd).trans (P.completed_le S T W)) ha.le
  rw [jointBase_cost P S T W,add_div]
  linarith only [hb,hcost]

end RowProgram
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.joint_typed
#print axioms Erdos137.Calibration.RowProgram.jointBase_pair
#print axioms Erdos137.Calibration.RowProgram.jointBase_cost
#print axioms Erdos137.Calibration.RowProgram.rear_loss_joint
