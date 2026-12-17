import ScalarFramePriorCoarse
import OAI.NumberTheory.Beal.WindowPrice.Price
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Profile Real
variable {Q R : Type} [AddCommGroup Q] [AddCommGroup R] [Finite Q] [Finite R]
  {J : Sector} {f : X → Q} {d T : ℝ}

def splitKernel (φ : Q →+ R) (hp : Function.Surjective φ) : Q ≃ R × φ.ker where
  toFun x := (φ x,⟨x - (hp (φ x)).choose,by
    rw [AddMonoidHom.mem_ker,map_sub,(hp (φ x)).choose_spec,sub_self]⟩)
  invFun y := y.2.1 + (hp y.1).choose
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨y,t⟩
    have ht : φ t.1 = 0 := t.property
    have hg : φ (t.1 + (hp y).choose) = y := by rw [map_add,ht,(hp y).choose_spec,zero_add]
    exact Prod.ext hg (Subtype.ext (by simp only [hg,add_sub_cancel_right]))

theorem full [Profiles] (B : WindowPrice.System K) (φ : Q →+ R)
    (hp : Function.Surjective φ) (hf : A.Typed J f) (hd : d ≤ T)
    {V U S : Test K A} (hv : V ≤ U)
    (hl : ∀ L : ScaledModel B.v₀ 0, Read.tap (up d) (fun _ => f) ≤ U.read L)
    (hu : ∀ L : ScaledModel B.v₀ 0, Read.tap (up T) (fun _ => φ ∘ f) ≤ U.read L)
    (hs : ∀ L : ScaledModel B.v₀ 0, S.read L ≤ V.read L ⊔ Read.tap (up T) (fun _ => f))
    {b : ℝ} (ha : b + J.mass*T*log (Nat.card Q) ≤ B.C.cost S) :
    b + J.mass * (d * log (Nat.card Q) + (T-d) * log (Nat.card R)) ≤ B.C.cost U := by
  let e := splitKernel φ hp
  have hu' : B.C.cost S ≤ B.C.cost U + J.mass*(T-d)*log (Nat.card φ.ker) := by
    refine B.C_transfer.cost_le_of_ub fun L => ?_
    have hV : V.read L ≤ U.read L := by
      obtain ⟨D,rfl⟩ := exists_add_of_le hv
      rw [Test.read_add]
      exact le_sup_left
    exact (recover e hf hd hV (hl L) (hu L)).mono (hs L) le_rfl
  have he : log (Nat.card Q) = log (Nat.card R) + log (Nat.card φ.ker) := by
    rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,log_mul
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rw [he] at ha ⊢
  linarith only [ha,hu']

end
end Erdos137.Scalar.Frame.Cold.Prior
