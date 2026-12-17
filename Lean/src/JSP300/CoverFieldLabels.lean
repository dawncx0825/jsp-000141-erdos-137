import JSP300.CoverFieldFit
import JSP300.Conjugates

namespace Erdos364.CoverField
open Directions Quadratic IsUltrametricDist
noncomputable section

variable {F : Type*} [Field F] {u : F}

def flagError (hr : u^2 = 3) (q : F) (i : Fin 12) : F :=
  q*embed hr (basis i).x - embed hr (basis i).y

def flagHot (hr : u^2 = 3) (q : F) (i : Fin 12) : F :=
  embed hr (basis i).v - q*embed hr (basis i).u

def flagRatio (hr : u^2 = 3) (q : F) (i : Fin 12) : F :=
  flagError hr q i / flagHot hr q i

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {r ζ z I : K} {n : ℕ}

lemma flag_slope_unit (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (j : ℕ) :
    let F := flag sq_root j
    ‖embed hr F.y-ζ*embed hr F.x‖ = 1 := by
  have hr' : ‖r‖ ≤ 1 := by rw [← embed_root hr]; exact small hr _
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  have hu := (unit_norm (by decide) hζ.pow_eq_one).le
  have h2 : ‖(2:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have sub (x y : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact Jet.plus hx (by rwa [norm_neg])
  have ht : ‖r+1-ζ‖ = 1 := by
    have h : (r+1-ζ)*((1+ζ)*(2-r)) = 1 := by
      linear_combination (r-2)*hz - hr
    refine le_antisymm (sub _ _ (Jet.plus hr' norm_one.le) hu) ?_
    have hc := Jet.mul_bound (Jet.plus norm_one.le hu) (sub _ _ h2 hr')
    simpa [← norm_mul,h] using mul_le_of_le_one_right (norm_nonneg (r+1-ζ)) hc
  induction j with
  | zero =>
    simp only [flag,Directions.base,embed_root,map_ofNat]
    have h : (r-ζ*2)^2 = -1 := by linear_combination hr+4*hz
    exact unit_norm (n:=4) (by decide) (by rw [show 4=2*2 by rfl,pow_mul,h]; norm_num)
  | succ j ih =>
    dsimp only [flag,turn] at ⊢
    rw [map_sub,map_mul,map_add,embed_root,map_one,map_add]
    let F := flag sq_root j
    rw [show (r+1)*embed hr F.y-embed hr F.x-ζ*(embed hr F.x+embed hr F.y)
      = (r+1-ζ)*(embed hr F.y-ζ*embed hr F.x) by linear_combination -embed hr F.x*hz]
    rw [norm_mul,ht,one_mul]
    exact ih

omit [CharZero K] in
lemma first_scale (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hu : ‖z‖ = 1) (hd : z+1 ≠ 0) :
    ‖z+1‖ * max 1 ‖Orbit.coord r ζ z‖ = 1 := by
  obtain ⟨hx,hy,he⟩ := Jet.inactive_coords hr hz hu
  have h : (z+1)*Orbit.coord r ζ z = ζ*z+(r-ζ) := by
    unfold Orbit.coord
    rw [mul_div_cancel₀ _ hd]; ring
  rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,← norm_mul,h]
  exact le_antisymm (max_le hx hy) (le_max_iff.mpr (he.imp Eq.ge Eq.ge))

omit [CharZero K] in
lemma inactive_order (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hu : ‖z‖ = 1) (hd : z+1 ≠ 0) :
    ‖z+1‖ = 1 ↔ ‖Orbit.coord r ζ z‖ ≤ 1 := by
  have h := first_scale hr hz hu hd
  constructor
  · intro hx
    rw [hx,one_mul] at h
    exact max_eq_left_iff.mp h
  · intro hq
    rwa [max_eq_left hq,mul_one] at h

omit [CharZero K] in
lemma inactive_coord (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hu : ‖z‖ = 1) (hd : z+1 ≠ 0) :
    Jet.inactiveRatio r ζ z = if ‖Orbit.coord r ζ z‖ ≤ 1 then Orbit.coord r ζ z
      else (Orbit.coord r ζ z)⁻¹ := by
  unfold Jet.inactiveRatio
  simp only [inactive_order hr hz hu hd,← add_sub_assoc]
  unfold Orbit.coord
  rw [inv_div]

lemma flag_error_norm (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hu : ‖z‖ = 1) (hd : z+1 ≠ 0) (i : Fin 12) :
    ‖flagError hr (Orbit.coord r ζ z) i‖ = ‖z-ζ^i.val‖ * max 1 ‖Orbit.coord r ζ z‖ := by
  have hζ : ζ^2-embed hr root*ζ+1 = 0 := by rwa [embed_root]
  have h := difference (embed hr) root ζ (ζ^i.val) z _ (fits _ sq_root hζ i.val)
  have hh : (z+1)*flagError hr (Orbit.coord r ζ z) i =
      -wedge (embed hr) root ζ z (flag sq_root i.val) := by
    unfold flagError basis Orbit.coord wedge
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hd,embed_root]
    ring
  apply mul_left_cancel₀ (norm_pos_iff.mpr hd).ne'
  rw [← norm_mul,hh,norm_neg,h,norm_mul,flag_slope_unit hr hz i.val,mul_one,
    mul_left_comm,first_scale hr hz hu hd,mul_one]

theorem near_iff (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hu : ‖z‖ = 1) (hd : z+1 ≠ 0) (i : Fin 12) :
    ‖z-ζ^i.val‖*‖(6:K)‖ ≤ ‖(n:K)‖ ↔
      ‖flagError hr (Orbit.coord r ζ z) i * 6‖ ≤
        max ‖(n:K)‖ ‖Orbit.coord r ζ z * (n:K)‖ := by
  have hm : 0 < max 1 ‖Orbit.coord r ζ z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_mul,flag_error_norm hr hz hu hd i,norm_mul,mul_right_comm]
  rw [mul_comm ‖Orbit.coord r ζ z‖,show max ‖(n:K)‖ (‖(n:K)‖ * ‖Orbit.coord r ζ z‖) =
    ‖(n:K)‖ * max 1 ‖Orbit.coord r ζ z‖ by rw [mul_max_of_nonneg _ _ (norm_nonneg _),mul_one]]
  exact (mul_le_mul_iff_left₀ hm).symm

end
end Erdos364.CoverField
