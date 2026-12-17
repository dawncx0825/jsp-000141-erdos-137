/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/NeutralSubstitution/Star.lean,
Apache License 2.0. Adapted to quadratic flags and relative denominator primes.
-/
import NeutralAux
import OAI.NumberTheory.Beal.NeutralSubstitution.Star

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Erdos364.Relative.Neutral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open NeutralSubstitution (Signals)
open Cone WindowPrice
open scoped Classical

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

variable {s : Input R K} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ σ i k) ((a.D σ i).hi * d) (mul_nonneg (a.D σ i).hi_pos.le hd)

variable [Fintype J]

/-- The readings on auxiliary rows. -/
def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (auxWin Y a hd i k j σ) ((a.D σ i).scale κ hκ) (Y.t j)

lemma star_discount (hκ : 0 < κ) :
    (star Y a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (auxWin Y a hd i k j σ) ((a.D σ i).scale κ hκ) (Y.t j - d) := by
  have h (σ : Gal(K/ℚ)) (i : Fin m) : κ * ((a.D σ i).hi * d / (κ * (a.D σ i).hi)) = d := by
    have := (a.D σ i).hi_pos
    field_simp
  simp [star, Test.win, auxWin, Signals.rowWin, h]

variable (s S p m)
open scoped Topology

/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : Gal(K/ℚ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s S d p m, (∀ σ i, B ≤ (a.D σ i).lo) →
      (∀ σ i, (a.D σ i).lo / (a.D σ i).hi = z σ) →
        κ * (star Y a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M (σ : Gal(K/ℚ)) := Y.cut.I.mass * |WindowPrice.psi (z σ) + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ σ : Gal(K/ℚ), M σ / B) atTop (𝓝 0) := by
    simp only [← Finset.sum_div]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (auxWin Y a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits σ i k).small)
  have hw : (a.D σ i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D σ i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D σ i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha σ i
  calc
    _ = (a.D σ i).width *
        (Y.cut.I.mass * (WindowPrice.psi (z σ) + (auxWin Y a hd i k j σ).rms)) := by
          rw [show (auxWin Y a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M σ :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D σ i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M σ / B := by ring

end Erdos364.Relative.Neutral
