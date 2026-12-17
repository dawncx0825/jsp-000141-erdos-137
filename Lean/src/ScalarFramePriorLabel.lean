import ScalarFramePriorHide
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable [IsGalois ℚ K] [Profiles] {ι : Type} [Finite ι] {B : ι → Band}

omit [Nonempty X] in
theorem one_label (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hz : W.Assigns (fun _ => A) z) (hx : A.Typed J x) (ha : A.Typed J a)
    (hf : ∀ (σ : Gal(K/ℚ)) y, σ • a y = a y)
    (hr : ∀ y, x y - a y ≠ 0 →
      log v.resPrime.val ≤ -log (v.abv (x y - a y : 𝓞 K)))
    (ht : 0 ≤ t)
    (hc : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ B i)
    (hl : ∀ i, t * (B i).hi ≤ κ * log v.resPrime.val)
    (hw : ∀ j, L.RealizesProfile W (.full J) ((B j).up 0 t) (fun i w => x (z i w))) :
    W.At (up t) (fun i w => modO v.resPrime.val (a (z i w))) := by
  refine Jets.covers (x:=fun i w => a (z i w)) (I:=J) lower hk hu ht hc hl ?_
  intro σ j
  have hδ : A.Typed J (fun y => x y - a y) :=
    fun _ _ h => congrArg₂ (·-·) (hx h) (ha h)
  have hy := hide (L:=L) hz hδ ht (D:=B j) (fun y hn =>
    (hl j).trans (mul_le_mul_of_nonneg_left (hr y hn) hk.le))
  exact ((hw j).sub hy).congr (.of_forall fun i => funext fun w => by
    simp only [Pi.sub_apply,Pi.smul_apply,hf,sub_sub_cancel])

end
end Erdos137.Scalar.Frame.Cold.Prior
