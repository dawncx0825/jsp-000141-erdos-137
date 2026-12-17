/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/NeutralSubstitution/Denominators.lean,
Apache License 2.0. Adapted to quadratic flags and relative denominator primes.
-/
import RelativePrime
import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative.Neutral
open Real Filter OAI.NumberTheory.Beal
open NeutralSubstitution (denominators denominators_anti logBand logBand_lo logBand_hi)
open scoped Topology Classical

def dens (S : Nat.Primes → Prop) (I D : Band) := (denominators I D).filter S

def denLog (S : Nat.Primes → Prop) (I D : Band) : ℝ := ∑ p ∈ dens S I D, log p.val

lemma dens_anti (S : Nat.Primes → Prop) (I : Band) : Antitone (dens S I) :=
  fun _ _ h => Finset.monotone_filter_left _ (denominators_anti I h)

variable {S : Nat.Primes → Prop} (h : PrimeResult S)
include h

private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ (PrimeEstimate.primes (log x)).filter S, log p.val) / x) atTop (𝓝 (1/2)) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, show (∑ p ∈ (PrimeEstimate.primes (log x)).filter S, log p.val) / x - 1/2 =
      ((∑ p ∈ (PrimeEstimate.primes (log x)).filter S, log p.val) - x/2)/x by field_simp <;> ring, abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ (PrimeEstimate.primes (log (a * exp t))).filter S, log p.val) / exp t)
      atTop (𝓝 ((1/2)*a)) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog S I (logBand hg t) / exp t)
      atTop (𝓝 ((1 / I.lo - exp g / I.hi)/2)) := by
  rw [show (1 / I.lo - exp g / I.hi)/2 = (1/2)*(1/I.lo) - (1/2)*(exp g/I.hi) by ring]
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  have hd (a b : Finset Nat.Primes) : (a \ b).filter S = a.filter S \ b.filter S := by
    ext p; simp; tauto
  rw [denLog, dens, denominators,hd, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [Finset.mem_filter] at *
  refine ⟨?_,hp.2⟩
  rw [PrimeEstimate.mem_primes]
  have hmem := PrimeEstimate.mem_primes.mp hp.1
  exact hmem.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

end Erdos364.Relative.Neutral
