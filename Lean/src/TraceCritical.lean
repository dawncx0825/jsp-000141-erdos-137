import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/- The multiplier identity, without dividing by a zeta value.
The two inputs to the bilinear pairing are evaluated at s and 1-s. -/
namespace Erdos137.Trace
open Complex Filter Topology
open scoped Real
noncomputable section

def kernel (s : ℂ) := (digamma (s/2) - log π) / 2

theorem gammaDerivative {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gammaℝ (Gammaℝ s * kernel s) s := by
  have hp : 0 < (s/2).re := by rw [div_ofNat_re]; positivity
  have hg := differentiableAt_Gamma (s/2) (by
    intro m e
    rw [e,neg_re,natCast_re] at hp
    exact hp.not_ge (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hc := ((hasDerivAt_id' s).neg.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hd := hg.hasDerivAt.comp s ((hasDerivAt_id' s).div_const 2)
  convert hc.mul hd using 1
  all_goals try rfl
  simp only [kernel,Gammaℝ_def,digamma_def,logDeriv_apply,Pi.neg_apply,Function.comp_apply]
  have h := Gamma_ne_zero_of_re_pos hp
  field_simp
  ring

theorem completedDerivative {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) :
    HasDerivAt completedRiemannZeta
      (Gammaℝ s * (deriv riemannZeta s + kernel s * riemannZeta s)) s := by
  have hn : s ≠ 1 := fun e => by simp [e] at hu
  have ht := (gammaDerivative hs).mul (differentiableAt_riemannZeta hn).hasDerivAt
  have hw : (fun z => Gammaℝ z * riemannZeta z) =ᶠ[𝓝 s] completedRiemannZeta := by
    filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hs] with z hz
    have hz' : z ≠ 0 := fun e => by simp [e] at hz
    rw [riemannZeta_def_of_ne_zero hz',mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz)]
  convert ht.congr_of_eventuallyEq hw.symm using 1
  ring

theorem criticalPair {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) :
    -(deriv riemannZeta s) * riemannZeta (1-s) -
      riemannZeta s * deriv riemannZeta (1-s) =
      (kernel s + kernel (1-s)) * riemannZeta s * riemannZeta (1-s) := by
  have hp : 0 < (1-s).re := by rw [sub_re,one_re]; linarith
  have hp' : (1-s).re < 1 := by rw [sub_re,one_re]; linarith
  have hf := (completedDerivative hp hp').comp s ((hasDerivAt_id' s).const_sub 1)
  have ht : completedRiemannZeta ∘ (fun z => 1-z) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  rw [ht] at hf
  have hd := hf.unique (completedDerivative hs hu)
  have hz (z : ℂ) (h : 0 < z.re) :
      Gammaℝ z * riemannZeta z = completedRiemannZeta z := by
    have h0 : z ≠ 0 := fun e => by simp [e] at h
    rw [riemannZeta_def_of_ne_zero h0,mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos h)]
  have he : Gammaℝ (1-s) * riemannZeta (1-s) = Gammaℝ s * riemannZeta s := by
    rw [hz _ hp,hz _ hs,completedRiemannZeta_one_sub]
  apply mul_left_cancel₀ (Gammaℝ_ne_zero_of_re_pos hs)
  linear_combination (riemannZeta (1-s))*hd +
    (deriv riemannZeta (1-s) + kernel (1-s) * riemannZeta (1-s))*he

/-- One may use any common prefactor, in particular the Mellin transform
factor (1-9^(1-s))/s. This remains valid at every critical zero. -/
theorem criticalProduct (s : ℂ) (A : ℂ → ℂ) (hs : s.re = 1/2) :
    let U := fun t => A t * riemannZeta t
    let V := fun t => -A t * deriv riemannZeta t
    (V s * U (1-s) + U s * V (1-s))/2 =
      (kernel s + kernel (1-s))/2 * U s * U (1-s) := by
  dsimp only
  linear_combination A s*A (1-s)/2 * criticalPair (s:=s) (by linarith) (by linarith)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.criticalProduct
