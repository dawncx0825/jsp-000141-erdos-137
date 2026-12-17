import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.Cone.Geometry

/- The equal-mass construction of OAI.NumberTheory.Beal.Angle.Small,
adapted to arbitrary tree depths by applying Sector.mass_mvt at each node. -/
namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal Cone
open scoped Classical BigOperators
noncomputable section
variable {η c : ℝ} {D d : ℕ} {I : Sector}


def rim (η : ℝ) := (1+η)*(η^2/100)

def Located (η c : ℝ) (I : Sector) :=
  c - rim η < I.lo ∧ I.hi < c + rim η ∧ I.mass = η^2/100

structure Narrow (η : ℝ) (D : ℕ) : Prop where
  pos : 0 < η
  small : η ≤ 1/10
  near : ((D:ℝ)+1)^2 * η ≤ 1/8

namespace Narrow
variable (h : Narrow η D)
include h

theorem rim_bound : 0 < rim η ∧ rim η ≤ η^2/50 ∧ rim η ≤ η/24 := by
  have h1 := h.pos
  have h2 := h.small
  have hb : rim η ≤ η^2/50 := by
    unfold rim
    linarith [sq_nonneg η,mul_le_mul_of_nonneg_right h2 (sq_nonneg η)]
  exact ⟨by unfold rim;positivity,hb,by nlinarith⟩

theorem center_bound (hc : |c| ≤ D*η/8) :
    |c| + rim η ≤ 1 ∧ (|c| + rim η)^2 ≤ η/8 := by
  have hp := h.pos
  have hb : |c| + rim η ≤ ((D:ℝ)+1)*η := by
    nlinarith [h.rim_bound.2.2,show (0:ℝ) ≤ D by positivity]
  have hn := h.rim_bound.1
  have hh : (|c| + rim η)^2 ≤ η/8 := calc
    _ ≤ (((D:ℝ)+1)*η)^2 := by gcongr
    _ = ((D:ℝ)+1)^2*η*η := by ring
    _ ≤ η/8 := by linarith [mul_le_mul_of_nonneg_right h.near hp.le]
  exact ⟨by nlinarith [h.small],hh⟩

theorem high (hc : |c| ≤ D*η/8) (hr : 0 < rim η) :
    η^2/100 < (Sector.mk (c-rim η) (c+rim η) (by linarith)).mass := by
  obtain ⟨s,hs,he⟩ := (Sector.mk (c-rim η) (c+rim η) (by linarith)).mass_mvt
  have hs₁ : c-rim η ≤ s := hs.1
  have hs₂ : s ≤ c+rim η := hs.2
  have ht : |s| ≤ |c|+rim η :=
    abs_le.mpr ⟨by linarith [neg_le_abs c],by linarith [le_abs_self c]⟩
  have hq : s^2 ≤ η/8 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans (h.center_bound hc).2
  let u := Real.sqrt (1+s^2)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : u^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have hv : u^3 < 1+η := calc
    _ ≤ u^2*u^2 := by
      rw [pow_succ _ 2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ ≤ (1+η/8)*(1+η/8) := by gcongr <;> nlinarith [h.pos]
    _ < 1+η := by nlinarith [h.small,h.pos]
  rw [he,lt_div_iff₀ (by positivity)]
  dsimp
  have hm := mul_lt_mul_of_pos_right hv (show 0 < η^2/100 by have := h.pos;positivity)
  unfold rim
  unfold u at hm
  linarith

theorem locate (hc : |c| ≤ D*η/8) : ∃ I, Located η c I := by
  let f (r : ℝ) := ((c+r)/Real.sqrt (1+(c+r)^2) - (c-r)/Real.sqrt (1+(c-r)^2))/2
  have h1 := h.pos
  have l : f 0 < η^2/100 := by simp [f];positivity
  have u := h.high hc h.rim_bound.1
  rw [Sector.mass_eq] at u
  have hh : η^2/100 < f (rim η) := u
  have hc' : Continuous f := by unfold f;fun_prop (disch := intro; positivity)
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Ioo h.rim_bound.1.le hc'.continuousOn ⟨l,hh⟩
  exact ⟨⟨c-r,c+r,by linarith⟩,by dsimp;linarith,by dsimp;linarith,(Sector.mass_eq _).trans he⟩

end Narrow

end
end Erdos137.Scalar.Frame.Cold.Shadow
