import ScalarFramePriorHide
import OAI.NumberTheory.Beal.WindowPrice.Local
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

variable [L.WindowLaws] {c : Cut} {b : 𝓞 K}

def tilt (v : FinPlace K) (κ : ℝ) (b : 𝓞 K) := κ * -log (v.abv b)

theorem restore_profile {x y : W.Val (fun _ => 𝓞 K)} (hb : b ≠ 0)
    (hy : L.RealizesProfile W c (D.up 0 t) y)
    (hd : W.HasTapMod c t 0 (fun i w => y i w - b*x i w)) :
    L.RealizesProfile W c (D.lid 0 t (-(tilt v κ b))) x := by
  have h : L.RealizesProfile W c (D.up 0 t) (b • x) :=
    (hy.sub (ScaledModel.RealizesProfile.up_of_exact hd D)).congr
      (.of_forall fun i => funext fun w => by simp)
  have hg := (ScaledModel.RealizesProfile.smul_iff (D.window_up 0 t).toRadial hb).mp h
  refine hg.mono ((D.window_up 0 t).toRadial.tilt (L.val_glob hb).nonneg)
    (D.window_lid ..).toRadial fun r hr => ?_
  by_cases hm : r ∈ D
  · rw [D.lid_of_mem _ _ _ hm,D.up_of_mem _ _ hm,neg_div,← sub_eq_add_neg]
    exact max_le_max_left _ (sub_le_sub (le_max_right 0 t) (le_refl (tilt v κ b / r)))
  rw [D.lid_of_notMem _ _ _ hm]
  exact le_max_left ..

theorem restore_fee (w : Win K A) (hb : b ≠ 0) :
    (w.read L D t 0).UB (w.read L D t (-(tilt v κ b)))
      (Asymptotic.const L.U (w.cut.J.mass * (tilt v κ b * D.width))) := by
  have hu : 0 ≤ tilt v κ b := (L.val_glob hb).nonneg
  have h := w.read_ub_excess L (D:=D) (h:=t) (h':=t) (s:=0) (s':= -(tilt v κ b))
    (a:=0) (b:=tilt v κ b)
    (fun _ hr => add_nonneg le_rfl (div_nonneg hu (D.mem_pos hr).le))
    (fun _ _ => (by ring : _ = _).le)
  simpa only [mul_zero,zero_add] using h

end
end Erdos137.Scalar.Frame.Cold.Prior
