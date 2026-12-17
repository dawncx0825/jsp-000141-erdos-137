import UpPolarCommon
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus NumberField Finset Filter Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {n : ℕ} {I : Type} [Fintype I] (c : I → Cut)
  (f : I → Fin n → X → 𝓞 K) (hf : ∀ u j, A.Typed (c u).I (f u j))
  (h : I → Fin n → ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

def rowTest := ∑ i, ∑ j, Test.tap (K:=K) ⟨c i,f i j,hf i j,0⟩ (h i j)

omit [NumberField K] [Finite X] [Nonempty X] in
theorem rowTest_pure : (rowTest c f hf h).Pure := by
  unfold rowTest
  refine sum_induction _ (fun t : Test K A => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  intro u _
  refine sum_induction _ (fun t : Test K A => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  simp [Test.Pure,Test.tap]

theorem read_rows :
    (rowTest c f hf h).read L = univ.sup fun i => levels L.series A (c i) (f i) (h i) := by
  simp only [rowTest,Test.read_sum,Test.read_tap]
  rfl

variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    (S : Test K A) (T : Test K B)

def pairedTest : Test K (A.prod B) := S.pull Env.local_fst + T.pull Env.local_snd

theorem read_paired :
    (pairedTest S T).read L =
      (S.read L).left (fun _ => B) ⊔ (T.read L).right (fun _ => A) := by
  rw [pairedTest,Test.read_add,Test.read_pull,Test.read_pull]

theorem paired_cost [Profiles] (W : WindowPrice.System K) :
    W.C.cost (pairedTest S T) = W.C.cost S + W.C.cost T :=
  W.C_transfer.cost_prod _ _

theorem read_rows_left :
    ((rowTest c f hf h).pull (Env.local_fst (B:=B))).read L =
      univ.sup fun i => levels L.series (A.prod B) (c i) (fun j x => f i j x.1) (h i) := by
  simp only [rowTest,map_sum,Test.tap,Test.pull_run,Test.read_sum,Test.read_run]
  rfl

theorem read_rows_right :
    ((rowTest c f hf h).pull (Env.local_snd (A:=B))).read L =
      univ.sup fun i => levels L.series (B.prod A) (c i) (fun j x => f i j x.2) (h i) := by
  simp only [rowTest,map_sum,Test.tap,Test.pull_run,Test.read_sum,Test.read_run]
  rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.read_paired
#print axioms Erdos137.Calibration.paired_cost
#print axioms Erdos137.Calibration.read_rows_left
#print axioms Erdos137.Calibration.read_rows_right
