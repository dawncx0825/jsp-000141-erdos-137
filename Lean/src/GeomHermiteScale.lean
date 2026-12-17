import GeomHermiteSquare
import GeomHermiteEntry
import GeomHermitePenalty

/- Complex scaling in the Cauchy bound. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Real Finset MvPolynomial
variable {ν : Type} [Fintype ν]

def linear (C : ℝ) (y : ν → ℂ) : ν → ℂ := fun i => exp (-C) * y i

def scaled (C : ℝ) (Z : ν → ν → ℂ) : ν → ν → ℂ := fun i j => exp (-2*C) * Z i j

private theorem scale_eval (C b : ℝ) (hb : 0 < b)
    (y : ν → ℂ) (Z : ν → ν → ℂ) (x : ν → ℂ) :
    2 * eval (fun i => ((√b * exp (-C) : ℝ) : ℂ) * x i)
      (quad ((2 * (b : ℂ))⁻¹) y Z) =
    2 * (√b : ℂ) * (∑ i, x i * linear C y i) -
      (∑ i, x i * act (scaled C Z) x i) := by
  simp only [quad, map_sub, map_mul, map_sum, eval_C, eval_X, Complex.ofReal_mul]
  rw [mul_sub]
  congr 1
  · rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by unfold linear; ring
  · rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold act scaled
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : (√b : ℂ)^2 = b := by exact_mod_cast Real.sq_sqrt hb.le
    have nz : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [show -2*C = -C + -C by ring, exp_add, Complex.ofReal_mul]
    field_simp
    ring_nf
    rw [h]
    ring

theorem real_bound (C b : ℝ) (hb : 0 < b) (y : ν → ℂ) (Z : ν → ν → ℂ)
    (hs : ∀ i j, Z i j = Z j i) (hp : Positive (scaled C Z)) (v : ν → ℂ)
    (hv : ∀ i, linear C y i = v i + act (scaled C Z) (bar v) i)
    (d : ν →₀ ℕ) (z : ν → ℂ) (hz : ∀ i, ‖z i‖ = radius C b (d i)) :
    (eval z (quad ((2 * (b : ℂ))⁻¹) y Z)).re ≤
      (b * cost v (linear C y) + ∑ i, (d i : ℝ))/2 := by
  let s := √b * exp (-C)
  have hs' : 0 < s := by unfold s; positivity
  let x := fun i => z i / (s : ℂ)
  have hx : (fun i => (s : ℂ) * x i) = z := by
    funext i
    unfold x
    exact mul_div_cancel₀ _ (by exact_mod_cast hs'.ne')
  have hn (i) : ‖x i‖^2 = (d i : ℝ) := by
    unfold x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs', hz]
    change (s * √(d i : ℝ) / s)^2 = _
    rw [mul_div_cancel_left₀ _ hs'.ne', Real.sq_sqrt (by positivity)]
  have h := congrArg Complex.re (scale_eval C b hb y Z x)
  rw [hx] at h
  have hw (a : ℂ) (r : ℝ) : ((r : ℂ) * a).re = r * a.re := by simp
  rw [Complex.sub_re, show (2 : ℂ)*(√b : ℂ) = ((2*√b : ℝ):ℂ) by push_cast; rfl,
    hw, show ∀ a : ℂ, (2*a).re = 2*a.re by intro a; simp,
    Complex.re_sum, Complex.re_sum] at h
  have hc := complete_square (scaled C Z) (fun i j => by simp [scaled, hs i j]) hp
    v (linear C y) hv x (√b)
  simp only [Real.sq_sqrt hb.le, hn, dot] at hc
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, h]
  exact hc

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.real_bound
