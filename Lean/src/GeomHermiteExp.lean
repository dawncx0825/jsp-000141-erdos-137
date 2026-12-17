import GeomHermiteCauchy
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import Mathlib.Analysis.SpecialFunctions.Exponential

/- Finite computation of coefficients in a formal exponential and
   a Cauchy bound by the real part on a possibly degenerate torus. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss Finset Filter
open scoped Topology
variable {ν A : Type} [CommRing A] [Algebra ℚ A]

def expTrunc (P : MvPolynomial ν A) (n : ℕ) :=
  ∑ j ∈ range n, MvPolynomial.C (algebraMap ℚ A (j.factorial : ℚ)⁻¹) * P ^ j

def expCoeff (P : MvPolynomial ν A) (d : ν →₀ ℕ) :=
  (expTrunc P (d.degree + 1)).coeff d

omit [Algebra ℚ A] in
theorem vanish_power (P : MvPolynomial ν A) (hP : P.coeff 0 = 0)
    (d : ν →₀ ℕ) {j : ℕ} (hj : d.degree < j) : (P ^ j).coeff d = 0 := by
  by_contra hn
  obtain ⟨e, he, eq⟩ := MvPolynomial.mem_support_pow (MvPolynomial.mem_support_iff.mpr hn)
  apply hj.not_ge
  rw [← eq, map_sum]
  calc
    j = ∑ _ : Fin j, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr fun hz => ?_
      have hm := MvPolynomial.mem_support_iff.mp (he i)
      exact hm (by rw [(Finsupp.degree_eq_zero_iff _).mp hz]; exact hP)

theorem coeff_trunc (P : MvPolynomial ν A) (hP : P.coeff 0 = 0)
    (d : ν →₀ ℕ) {n : ℕ} (hn : d.degree < n) :
    (expTrunc P n).coeff d = expCoeff P d := by
  unfold expCoeff expTrunc
  simp only [MvPolynomial.coeff_sum]
  symm
  refine sum_subset (range_mono hn) ?_
  intro i _ hi
  rw [MvPolynomial.coeff_C_mul]
  exact mul_eq_zero_of_right _ (vanish_power P hP d (j := i) (by simp at hi; omega))

theorem eval_trunc (P : MvPolynomial ν ℂ) (z : ν → ℂ) (n : ℕ) :
    MvPolynomial.eval z (expTrunc P n) =
      ∑ j ∈ range n, (MvPolynomial.eval z P) ^ j / j.factorial := by
  unfold expTrunc
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [div_eq_mul_inv, mul_comm]

private theorem tendsto_real (B : ℝ) :
    Tendsto (fun n => ∑ j ∈ range n, B ^ j / j.factorial) atTop (𝓝 (Real.exp B)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp B).tendsto_sum_nat

private theorem exp_tail_le (x : ℂ) {B : ℝ} (hx : ‖x‖ ≤ B) (n : ℕ) :
    ‖∑ j ∈ range n, x ^ j / j.factorial‖ ≤
    Real.exp x.re + (Real.exp B - ∑ j ∈ range n, B ^ j / j.factorial) := by
  have hx' : Tendsto (fun m => ∑ j ∈ range m, x ^ j / j.factorial) atTop (𝓝 (Complex.exp x)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  rw [← Complex.norm_exp]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds)
    (hx'.norm.add ((tendsto_real B).sub_const _))
  filter_upwards [eventually_ge_atTop n] with m hm

  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev, sum_range_sub_sum_range hm, sum_range_sub_sum_range hm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  gcongr

theorem exp_cauchy (P : MvPolynomial ν ℂ) (hP : P.coeff 0 = 0)
    (d : ν →₀ ℕ) (r : ν → ℝ) (hr : ∀ j, 0 ≤ r j) {L : ℝ}
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = r j) → (MvPolynomial.eval z P).re ≤ L) :
    mon d r * ‖expCoeff P d‖ ≤ Real.exp L := by
  let B := ∑ e ∈ P.support, mon e r * ‖P.coeff e‖
  have lim := (tendsto_const_nhds (x := Real.exp B) |>.sub (tendsto_real B)).const_add (Real.exp L)
  simp only [sub_self, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop d.degree] with n hn
  rw [← coeff_trunc P hP d hn]
  apply cauchy _ _ _ hr
  intro z hz
  have hB : ‖MvPolynomial.eval z P‖ ≤ B := by
    rw [expand_eval P z (Subset.refl _)]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [B, mon, Finsupp.prod, norm_prod, hz]
  rw [eval_trunc]
  exact (exp_tail_le _ hB n).trans (add_le_add_left (Real.exp_le_exp.mpr (h z hz)) _)

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.exp_cauchy
