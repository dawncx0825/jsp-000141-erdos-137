import GeomGroups

/- S §8. For a positive block saving one can use the ordinary OAI
   Win.rms fee for all auxiliary rows. A zero-saving, zero-flag block
   needs no substitution at all. Adapted to arbitrary ranks and sectors
   from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/NeutralSubstitution/Star.lean. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Real
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {κ δ C z B : ℝ}

/-- The numerator of each window has already been cleared. The band
   is given in relative units, before the common κ dilation. -/
structure Rows (E : Type) [Field E] [NumberField E] {X : Type} (A : Env X) where
  count : ℕ
  W : Fin count → Win E A
  D : Fin count → Band
  top : Fin count → ℝ

namespace Rows
variable (Y : Rows E A)

def test (hk : 0 < κ) : Test E A :=
  ∑ i, Test.win (Y.W i) ((Y.D i).scale κ hk) (Y.top i)

def saving (i : Fin Y.count) := (Y.W i).tau / (Y.D i).hi

theorem discount (hk : 0 < κ) :
    (Y.test hk).discount κ = ∑ i,
      Test.win (Y.W i) ((Y.D i).scale κ hk) (Y.top i - Y.saving i) := by
  have h (i) : κ * ((Y.W i).tau / (κ * (Y.D i).hi)) = Y.saving i := by
    have := (Y.D i).hi_pos
    unfold saving
    field_simp
  simp [test,Test.win,h]

def Short (C : ℝ) : Prop :=
  ∀ i (σ : E →+* ℂ) (x : X),
    ‖σ (((Y.W i).x x : E) / (Y.W i).d)‖ ≤ exp (-(Y.W i).tau) * C

variable [Finite X] [Nonempty X]

theorem rms (h : Y.Short C) (i : Fin Y.count) :
    (Y.W i).rms ≤ (3 + C^2) / 2 := by
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (Real.log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  rw [Finset.mul_expect]
  apply expect_le univ_nonempty
  intro σ _
  rw [Finset.mul_expect]
  apply expect_le univ_nonempty
  intro x _
  rw [two_mul,exp_add,← sq,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos _),← exp_neg]
  exact h i σ x

def rate (z C : ℝ) := |WindowPrice.psi z + (3 + C^2)/2|

theorem charge (hk : 0 < κ) (h : Y.Short C)
    (hz : ∀ i, (Y.D i).lo / (Y.D i).hi = z) (hB : 0 < B) (hlo : ∀ i, B ≤ (Y.D i).lo) :
    κ * (Y.test hk).fee ≤ (Y.count:ℝ) * rate z C / B := by
  rw [mul_div_assoc]
  have he : (Y.count:ℝ)*(rate z C / B) = ∑ _ : Fin Y.count, rate z C / B := by simp
  rw [he]
  simp only [test, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hk.ne', hz]
  have hm : 0 ≤ (Y.W i).cut.I.mass := by unfold Sector.mass; positivity
  have hc : (Y.W i).cut.I.mass * (WindowPrice.psi z + (Y.W i).rms) ≤ rate z C :=
    (mul_le_mul_of_nonneg_left
      ((add_le_add_right (Y.rms h i) _).trans (le_abs_self _)) hm).trans
      (mul_le_of_le_one_left (abs_nonneg _) (Y.W i).cut.I.mass_le_one)
  have hw : (Y.D i).width ≤ 1/B :=
    (sub_le_self _ (one_div_nonneg.mpr (Y.D i).hi_pos.le)).trans
      (one_div_le_one_div_of_le hB (hlo i))
  calc
    _ = (Y.D i).width * ((Y.W i).cut.I.mass *
        (WindowPrice.psi z + (Y.W i).rms)) := by field_simp
    _ ≤ 1/B * rate z C := (mul_le_mul_of_nonneg_left hc (Y.D i).width_pos.le).trans
      (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    _ = _ := by ring

end Rows
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Rows.discount
#print axioms Erdos137.Relative.Joint.Rows.charge
