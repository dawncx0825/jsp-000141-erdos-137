import UpPolarProgram
import UpPolarConcave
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

namespace RowProgram
variable (P : RowProgram K A B n I) (S : Test K A) (T : Test K B)


omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] in
theorem pure_map {f} (hf : B.Local A f) (h : S.Pure) : (S.pull hf).Pure := by
  induction S using Test.induct2 <;> simp_all [Test.Pure]

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem paired_pure (hs : S.Pure) (ht : T.Pure) : (pairedTest S T).Pure :=
  (Test.all_add ..).mpr ⟨pure_map _ _ hs,pure_map _ _ ht⟩

theorem pure_front (hs : S.Pure) (ht : T.Pure) : (P.forward S T).Pure := by
  exact paired_pure _ _ ((Test.all_add ..).mpr ⟨hs,rowTest_pure _ _ _ _⟩)
    ((Test.all_add ..).mpr ⟨ht,rowTest_pure _ _ _ _⟩)

theorem pure_rear (hs : S.Pure) (ht : T.Pure) : (P.reverse S T).Pure := by
  exact (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr ⟨paired_pure S T hs ht,rowTest_pure _ _ _ _⟩,
    pure_map _ _ (rowTest_pure _ _ _ _)⟩

theorem pure_center (hs : S.Pure) : (P.center S).Pure :=
  (Test.all_add ..).mpr ⟨hs,rowTest_pure _ _ _ _⟩

theorem cost_front [Profiles] (W : WindowPrice.System K) :
    W.C.cost (P.forward S T) =
      W.C.cost (P.xTest S (fun j => P.r (j.val+1))) + W.C.cost (P.yTest T (P.r 0)) :=
  paired_cost _ _ W

omit [Finite Y] [Nonempty Y] in
theorem x_concave [Profiles] (W : WindowPrice.System K)
    (g J : Fin n → ℝ) {a : ℝ} (ha : 0 < a) (s H : ℝ) :
    ConcaveOn ℝ (orderedBox n H) (fun x => mainBill x g J -
      (W.C.cost (P.xTest S x)/a - s)) := by
  let cmd : I × Fin n → Cmd K A :=
    fun ij => .tap ⟨P.c ij.1,P.Φ ij.1 (P.M ij.2),(P.active ij.1 _).mono (P.c ij.1).le,0⟩
  have he (x : Fin n → ℝ) : P.xTest S x =
      forwardTest S cmd (fun ij => P.d ij.1) Prod.snd x := by
    rw [forwardTest,Fintype.sum_prod_type]
    rfl
  simp_rw [he]
  exact forward_concave _ _ _ _ _ _ _ ha _ _

end RowProgram
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.pure_front
#print axioms Erdos137.Calibration.RowProgram.pure_rear
#print axioms Erdos137.Calibration.RowProgram.x_concave
