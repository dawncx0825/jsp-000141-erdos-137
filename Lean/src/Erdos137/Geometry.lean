import Erdos137.Reduction
import Erdos137.Gram

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral NumberField Real
open scoped Matrix BigOperators

namespace Erdos137.Beal
noncomputable section

def normSq (m i : ℝ) := m/4 + (i-m/2)^2/(m/4)

theorem metric_det {m : ℝ} (hm : 0 < m) (s : ℝ) : (metric m s).det = (s:ℂ)^2 := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [metric, Matrix.det_fin_two]
  field_simp
  ring

theorem metric_pair {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (i : ℤ) :
    let a := ![(i:ℂ), (1:ℂ)]
    (a ᵥ* (metric m s)⁻¹) ⬝ᵥ a = ((normSq m i/s : ℝ) : ℂ) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  dsimp only
  rw [Matrix.inv_def, metric_det hm, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, metric, normSq]
  field_simp
  ring

theorem metricFee {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (i : ℤ) :
    (atIndex i 0 0 le_rfl le_rfl).fee (metric m s) = log (normSq m i)/2 := by
  have hn : 0 < normSq m i := by unfold normSq; positivity
  have e : (fun t => ((atIndex i 0 0 le_rfl le_rfl).α t : ℂ)) = ![(i:ℂ), (1:ℂ)] := by
    funext t
    fin_cases t <;> simp [Flag.α,atIndex]
  unfold Flag.fee
  dsimp only
  rw [e, metric_pair hm hs, metric_det hm, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (div_pos hn hs),
    log_div hn.ne' hs.ne', log_pow]
  norm_num
  ring

theorem scale_pos {m : ℝ} (hm : 0 < m) (X : ℝ) : 0 < scale m X := by
  unfold scale
  positivity

variable (K : Type) [Field K] [NumberField K]

theorem paddedCost (B : BlockData) (hm : 1 ≤ B.m) (i : ℤ) :
    cost (padded K B hm) i = log (normSq B.m i)/2 := by
  have hp : 0 < (B.m:ℝ) := by positivity
  unfold cost
  simp only [paddedXi, metricFee hp (scale_pos hp _), Fintype.expect_const]

theorem paddedHeight (B : BlockData) (hm : 1 ≤ B.m) :
    (padded K B hm).j = log (scale B.m (B.a+B.m : ℕ)) := by
  have hp : 0 < (B.m:ℝ) := by positivity
  unfold Input.j
  simp only [paddedXi, metric_det hp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scale_pos hp _), log_pow, Nat.cast_ofNat, Fintype.expect_const]
  ring


theorem logScaleBound (m X : ℝ) (hm : 1 ≤ m) (hx : m+1 ≤ X) :
    log (scale m X) - 2*log (4*m) ≤ 2*log X - log (m/4) := by
  have hp : 0 < m := by linarith
  have xp : 0 < X := by linarith
  have e : scale m X = (4*m)^2*((X-m/2)^2/(m/4)+m/4+1/(2*m)) := by
    unfold scale
    field_simp
    ring
  have h := log_le_log (scale_pos hp X)
    (e.le.trans (mul_le_mul_of_nonneg_left (normalizedHeight m X hm hx) (sq_nonneg _)))
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_pow] at h
  norm_num at h
  linarith

def localBenefit (B : BlockData) (q : ℝ) (p : ℕ) :=
  primeMass B.a B.j p *
    (gain q (B.u (B.j p)) - B.u (B.j p) * (log (normSq B.m (B.m - (B.j p : ℝ)))/2))

theorem scalarOfBound (B : BlockData) (hm : 1 ≤ B.m) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (hb : B.b = band q hq hu) (h : (padded K B hm).Bound) :
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, localBenefit B q p) ≤
      (1-q)*(2*log (B.a+B.m : ℕ) - log ((B.m:ℝ)/4) - 2*log q) +
        2*(-(1-q)*(eulerMascheroniConstant+log (2*π)) - q*log q - (1-q)*log (1-q)) := by
  have h' := stripComparison (K := K) B (4*B.m) (by positivity)
    (padding B.m (B.a+B.m)) q hq hu hb h
  change (∑ p ∈ (block B.a (B.m+1)).primeFactors, contribution B (padded K B hm) q p) ≤
    B.b.width*((padded K B hm).j-2*log (4*B.m : ℕ)+2*B.b.len+4*theta B.b) at h'
  have e (p : ℕ) : contribution B (padded K B hm) q p = localBenefit B q p := by
    simp only [contribution,localBenefit,paddedCost,Int.cast_sub,Int.cast_natCast]
  simp only [e,paddedHeight,hb,width,len,Nat.cast_mul,Nat.cast_ofNat] at h'
  have hm' : (1:ℝ) ≤ B.m := by exact_mod_cast hm
  have hx' : (B.m:ℝ)+1 ≤ (B.a+B.m : ℕ) := by
    exact_mod_cast (show B.m+1 ≤ B.a+B.m by have := B.ha; omega)
  have ht := thetaCost q hq hu
  rw [width] at ht
  linarith [mul_le_mul_of_nonneg_left (logScaleBound _ _ hm' hx') (sub_nonneg.mpr hu.le)]

end
end Erdos137.Beal
