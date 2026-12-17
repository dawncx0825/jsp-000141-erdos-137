import UpTensorTransfer
import OAI.NumberTheory.Beal.WindowPrice.Price
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators Topology
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
   (P : WindowPrice.System K) (v : FinPlace K)

open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
variable {b : ℕ} {J : Type} [Fintype J] [Nonempty J]
  (c : Fin b → Cut) (f : Fin b → J → X → 𝓞 K)
  (hf : ∀ u j, A.Typed (c u).I (f u j)) (S : Test K A)

def batch (H : J → ℝ) := S + ∑ u, ∑ j, Test.tap ⟨c u,f u j,hf u j,0⟩ (H j)

variable {κ : ℝ} (L : ScaledModel v κ)
def segment (H : J → ℝ) (u : Fin b) : Read L.series (fun _ => A) :=
  univ.sup fun j => Read.tapMod (c u) (H j) 0 (f u j)

theorem batch_read (H : J → ℝ) :
    (batch c f hf S H).read L = S.read L ⊔ univ.sup (segment (A:=A) v c f L H) := by
  simp only [batch,Test.read_add,Test.read_sum,Test.read_tap]
  rfl

theorem batch_cost (d H : J → ℝ) (p : J → ℝ) (R ω : ℝ)
    (hω : ∀ u, (c u).J.mass = ω)
    (h : ∀ u : Fin b, ∀ V : Read L.series (fun _ => A), (batch c f hf S d).read L ≤ V →
      (V ⊔ segment v c f L H u).cost - V.cost ≤
        ProbeCalculus.BProbe.scale L.U (c u).J (∑ j, (H j-d j)*(p j + R))) :
    ((batch c f hf S H).read L).cost - ((batch c f hf S d).read L).cost ≤
      Asymptotic.const L.U ((b * (Fintype.card J:ℝ) * ω) *
        (𝔼 i, (H i - d i) * (p i + R))) := by
  let V := (batch c f hf S d).read L
  let w := segment v c f (A:=A) L H
  have he : (batch c f hf S H).read L ≤ V ⊔ univ.sup w := by
    rw [batch_read]
    exact sup_le_sup (show S.read L ≤ V by unfold V; rw [batch_read]; exact le_sup_left) le_rfl
  refine (sub_le_sub (Read.cost_mono he) (le_refl V.cost)).trans ?_
  change (V ⊔ univ.sup w).cost - V.cost ≤ _
  rw [← progress_cost]
  refine (sum_le_sum (s:=univ) (fun u _ => h u (progress V w u.val) le_sup_left)).trans_eq ?_
  simp only [ProbeCalculus.BProbe.scale_apply,hω,← map_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  congr 1
  rw [expect_eq_sum_div_card,card_univ]
  have : (Fintype.card J:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.batch_cost
