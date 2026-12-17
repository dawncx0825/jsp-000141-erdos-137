import Erdos137.Geometry

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral NumberField Real
open scoped Matrix BigOperators

namespace Erdos137.Beal
noncomputable section

/-- Padding for the row (10X,10) with center 6 and radius 5/2. -/
def radiusPad (X : ℕ) : Fin 15 → Fin 2 → ℤ :=
  pushRow (24*(X:ℤ)-169) (4*(X:ℤ)-24) <|
  pushRow 7 1 <| pushRow 7 1 <| pushRow 7 1 <|
  pushRow 7 1 <| pushRow 7 1 <| pushRow 7 1 <|
  pushRow 6 1 <| (fun _ : Fin 7 => ![1,0])

def radiusNorm (x : ℝ) := 5/2 + (x-6)^2/(5/2)

def radiusScale (X : ℝ) := 100*((X-6)^2/(5/2)+5/2)+20

def radiusMetric (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s*(169/10) : ℝ), (s*(12/5) : ℝ); (s*(12/5) : ℝ), (s*(2/5) : ℝ)]

theorem radiusDet (s : ℝ) : (radiusMetric s).det = (s:ℂ)^2 := by
  simp [radiusMetric, Matrix.det_fin_two]
  ring

theorem radiusPair {s : ℝ} (hs : 0 < s) (i : ℤ) :
    let a := ![(i:ℂ), (1:ℂ)]
    (a ᵥ* (radiusMetric s)⁻¹) ⬝ᵥ a = ((radiusNorm i/s : ℝ) : ℂ) := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  dsimp only
  rw [Matrix.inv_def, radiusDet, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, radiusMetric, radiusNorm]
  field_simp
  ring

theorem radiusFee {s : ℝ} (hs : 0 < s) (i : ℤ) :
    (atIndex i 0 0 le_rfl le_rfl).fee (radiusMetric s) = log (radiusNorm i)/2 := by
  have hn : 0 < radiusNorm i := by unfold radiusNorm; positivity
  have e : (fun t => ((atIndex i 0 0 le_rfl le_rfl).α t : ℂ)) = ![(i:ℂ), (1:ℂ)] := by
    funext t
    fin_cases t <;> simp [Flag.α,atIndex]
  unfold Flag.fee
  dsimp only
  rw [e, radiusPair hs, radiusDet, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (div_pos hn hs),
    log_div hn.ne' hs.ne', log_pow]
  norm_num
  ring

theorem radiusScale_pos (X : ℝ) : 0 < radiusScale X := by
  unfold radiusScale
  positivity

variable (K : Type) [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
theorem radiusXi (B : BlockData) (σ : K →+* ℂ) :
    (blockInput K B 10 (by decide) (radiusPad (B.a+B.m))).Xi σ =
      radiusMetric (radiusScale (B.a+B.m : ℕ)) := by
  ext i j : 1
  rw [xiEntry]
  simp only [radiusPad, gramPush]
  fin_cases i <;> fin_cases j <;>
    simp [gram,leading,radiusMetric,radiusScale] <;> ring

theorem radiusCost (B : BlockData) (i : ℤ) :
    cost (blockInput K B 10 (by decide) (radiusPad (B.a+B.m))) i =
      log (radiusNorm i)/2 := by
  unfold cost
  simp only [radiusXi, radiusFee (radiusScale_pos _), Fintype.expect_const]

theorem radiusHeight (B : BlockData) :
    (blockInput K B 10 (by decide) (radiusPad (B.a+B.m))).j =
      log (radiusScale (B.a+B.m : ℕ)) := by
  unfold Input.j
  simp only [radiusXi, radiusDet, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radiusScale_pos _), log_pow, Nat.cast_ofNat, Fintype.expect_const]
  ring

theorem radiusLogBound (X : ℝ) (hx : 12 ≤ X) :
    log (radiusScale X) - 2*log 10 ≤ 2*log X - log (5/2) := by
  have hp : 0 < X := by linarith
  have he : radiusScale X ≤ (10:ℝ)^2*(X^2/(5/2)) := by
    unfold radiusScale
    linarith
  have h := log_le_log (radiusScale_pos X) he
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
  linarith

def radiusBenefit (B : BlockData) (q : ℝ) (p : ℕ) :=
  primeMass B.a B.j p *
    (gain q (B.u (B.j p)) - B.u (B.j p) * (log (radiusNorm (B.m - (B.j p : ℝ)))/2))

theorem radiusScalar (B : BlockData) (hm : B.m = 12) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (hb : B.b = band q hq hu)
    (h : (blockInput K B 10 (by decide) (radiusPad (B.a+B.m))).Bound) :
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, radiusBenefit B q p) ≤
      (1-q)*(2*log (B.a+B.m : ℕ) - log (5/2) - 2*log q) +
        2*(-(1-q)*(eulerMascheroniConstant+log (2*π)) - q*log q - (1-q)*log (1-q)) := by
  have h' := stripComparison (K := K) B 10 (by decide) (radiusPad (B.a+B.m)) q hq hu hb h
  let s := blockInput K B 10 (by decide) (radiusPad (B.a+B.m))
  change (∑ p ∈ (block B.a (B.m+1)).primeFactors, contribution B s q p) ≤
    B.b.width*(s.j-2*log 10+2*B.b.len+4*theta B.b) at h'
  have e (p : ℕ) : contribution B s q p = radiusBenefit B q p := by
    simp only [s, contribution, radiusBenefit, radiusCost, Int.cast_sub, Int.cast_natCast]
  simp only [e] at h'
  simp only [s, radiusHeight, hb, width, len] at h'
  have hx : (12:ℝ) ≤ (B.a+B.m : ℕ) := by
    exact_mod_cast (show 12 ≤ B.a+B.m by omega)
  have ht := thetaCost q hq hu
  rw [width] at ht
  linarith [mul_le_mul_of_nonneg_left (radiusLogBound _ hx) (sub_nonneg.mpr hu.le)]

end
end Erdos137.Beal
