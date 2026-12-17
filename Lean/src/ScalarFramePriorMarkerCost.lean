import ScalarFramePriorEvolve
import OAI.NumberTheory.Beal.Calibration.MarkerBounds
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Q X P Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Z] [Fintype Q] {A : Env X}
  {n d : ℕ} {J : Sector} {weight : P → ℝ} {I : P → Fin n → Sector}
  {T : Finset P} {H : Q → ℝ} {e ℓ ht : ℝ}
  {x : Q → P → X → Vec K n}

open Real (log exp)
variable {W M : ℝ} {u : X → 𝓞 K} (hu : A.Typed J u)

theorem marker_rms (hw : 0 ≤ W)
    (hb : ∀ (σ : K →+* ℂ) (y : X), ‖σ (u y)‖ ≤ exp W) :
    (Win.marker J u hu).rms ≤ W + log 2 / 2 := by
  let _ := Fintype.ofFinite X
  have hh : (𝔼 σ : K →+* ℂ, 𝔼 y, ‖σ (u y)‖^2) ≤ (exp W)^2 := by
    refine Finset.expect_le Finset.univ_nonempty fun σ _ =>
      Finset.expect_le Finset.univ_nonempty fun y _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hb σ y) _
  have h₀ : 0 ≤ (𝔼 σ : K →+* ℂ, 𝔼 y, ‖σ (u y)‖^2) :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have hx : 1 ≤ exp W := Real.one_le_exp_iff.mpr hw
  have h : 1 + (𝔼 σ : K →+* ℂ, 𝔼 y, ‖σ (u y)‖^2) ≤ exp (2*W + log 2) := by
    rw [Real.exp_add,Real.exp_log (by norm_num),two_mul,Real.exp_add]
    nlinarith
  have h' := (Real.log_le_iff_le_exp (by positivity)).mpr h
  simp [Win.marker,Win.rms]
  linarith only [h']

theorem mark_fee (D D₀ : Band) (t : ℝ) (hd : D₀.len ≤ D.len)
    (hM : 0 < M) (hm : M ≤ D.lo) (hw : 0 ≤ W)
    (hb : ∀ (σ : K →+* ℂ) (y : X), ‖σ (u y)‖ ≤ exp W) :
    (mark hu D t).fee ≤
      J.mass * (1/M * (|WindowPrice.psi (D₀.lo / D₀.hi)| + W + log 2 / 2)) := by
  have h₁ := (WindowPrice.psi_le_of_len hd).trans (le_abs_self _)
  have h₂ := marker_rms hu hw hb
  have h₃ : D.width ≤ 1/M :=
    (sub_le_self _ (one_div_nonneg.mpr D.hi_pos.le)).trans (one_div_le_one_div_of_le hM hm)
  have h₄ : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  simp only [mark,Test.win,Test.fee_run,Cmd.fee]
  change J.mass * D.width * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ J.mass_pos.le
  exact (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂] :
    WindowPrice.psi (D.lo/D.hi)+(Win.marker J u hu).rms ≤
      |WindowPrice.psi (D₀.lo / D₀.hi)| + W + log 2 / 2) D.width_pos.le).trans
    (mul_le_mul_of_nonneg_right h₃ (by positivity))

end
end Erdos137.Scalar.Frame.Cold.Prior
