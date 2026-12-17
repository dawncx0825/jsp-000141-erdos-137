import ScalarFrameShadowAngle

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal Cone
open scoped Classical BigOperators
noncomputable section
variable {η c : ℝ} {D d : ℕ} {I : Sector}


namespace Narrow
variable (h : Narrow η D)
include h

/-- The equilibrium estimate for translated slopes, following the
calculation in OAI.NumberTheory.Beal.Angle.Small. -/
theorem equilibrium {x y z r₁ r₂ r : ℝ}
    (x₁ : c-η/8-rim η ≤ x) (x₂ : x ≤ c-η/8+rim η)
    (y₁ : c+η/8-rim η ≤ y) (y₂ : y ≤ c+η/8+rim η)
    (z₁ : c-rim η ≤ z) (z₂ : z ≤ c+rim η)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧
      r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith [h.rim_bound.2.2]
  have hp : 0 < y-x := by linarith [h.pos]
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    rw [show (r₁-r₂)*(y-x) = r*(x+y-2*z) by
      linear_combination -2 * hv + (x+y) * heq, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    rw [abs_le]
    constructor <;> linarith [h.rim_bound.2.1,mul_le_mul_of_nonneg_left hy h.pos.le]
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

set_option maxHeartbeats 650000 in
theorem split (hd : d < D) (hc : |c| ≤ d*η/8) (hi : Located η c I) :
    ∃ a : Angle, a.η = η ∧ a.mid = I ∧
      Located η (c-η/8) a.left ∧ Located η (c+η/8) a.right ∧
      |c-η/8| ≤ ((d+1:ℕ):ℝ)*η/8 ∧ |c+η/8| ≤ ((d+1:ℕ):ℝ)*η/8 := by
  have hp := h.pos
  have h1 : |c-η/8| ≤ ((d+1:ℕ):ℝ)*η/8 :=
    abs_le.mpr (by push_cast;constructor <;> linarith [abs_le.mp hc])
  have h2 : |c+η/8| ≤ ((d+1:ℕ):ℝ)*η/8 :=
    abs_le.mpr (by push_cast;constructor <;> linarith [abs_le.mp hc])
  have h3 : ((d+1:ℕ):ℝ)*η/8 ≤ D*η/8 := by gcongr;exact hd
  obtain ⟨l,hl⟩ := h.locate (h1.trans h3)
  obtain ⟨r,hr⟩ := h.locate (h2.trans h3)
  have h0 : |c| ≤ D*η/8 := hc.trans (by gcongr)
  have cn := (h.center_bound h0).1
  have ln := (h.center_bound (h1.trans h3)).1
  have rn := (h.center_bound (h2.trans h3)).1
  have h4 := h.rim_bound
  let wide : Sector := ⟨c-rim η,c+rim η,by linarith⟩
  have hw : wide.mass ≤ (1+η)*(η^2/100) := by
    obtain ⟨s,_,hs⟩ := wide.mass_mvt
    have h5 := one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith : (1:ℝ) ≤ 1+s^2)) (n:=3)
    rw [hs,div_le_iff₀ (by positivity)]
    change (c+rim η)-(c-rim η) ≤ rim η * _
    linarith [mul_le_mul_of_nonneg_left h5 h4.1.le]
  have L := hl.1
  have L' := hl.2.1
  have R := hr.1
  have R' := hr.2.1
  exact ⟨{
    η := η
    pos := hp
    small := h.small
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := I
    wide := wide
    left_le := by rw [Sector.le_iff]; dsimp; constructor <;> linarith [abs_le.mp (show |c-η/8| ≤ 1-rim η by linarith)]
    right_le := by rw [Sector.le_iff]; dsimp; constructor <;> linarith [abs_le.mp (show |c+η/8| ≤ 1-rim η by linarith)]
    mid_le_wide := Sector.le_iff.mpr ⟨hi.1.le,hi.2.1.le⟩
    wide_le := by rw [Sector.le_iff]; dsimp [wide]; constructor <;> linarith [le_abs_self c,neg_le_abs c]
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp [wide];linarith
    wide_lt_right := by dsimp [wide];linarith
    mass_left := hl.2.2
    mass_right := hr.2.2
    mass_mid := hi.2.2
    mass_wide_le := hw
    mean_lo := by dsimp [wide];linarith
    mean_hi := by dsimp [wide];linarith
    radii_wide := fun hx hy hz => h.equilibrium (L.le.trans hx.1) (hx.2.trans L'.le)
      (R.le.trans hy.1) (hy.2.trans R'.le) hz.1 hz.2
    }, rfl,rfl,hl,hr,h1,h2⟩

end Narrow

end
end Erdos137.Scalar.Frame.Cold.Shadow
