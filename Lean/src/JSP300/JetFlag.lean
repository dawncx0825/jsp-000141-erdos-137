import JSP300.JetActive

namespace Erdos364.Jet
open Erdos364.Directions
variable {K L R : Type*} [NormedField K] [NormedField L] [CommRing R]
  [IsUltrametricDist K] [IsUltrametricDist L] [CharZero K]
  {ζ z I : K} {n : ℕ} {r : R}

/-- A single basis at the active place works for every permitted jet.
The normalized ratio is integral both in value and at first order. -/
theorem active_ratio (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (hr : r^2 = 3)
    (hz : ζ^2-f r*ζ+1 = 0) (hI : I^2 = -1)
    (h : Triple n) (hn : ‖(n:K)‖ < 1) (he : z^12-1 = 2*I*n*z^6) :
    ∃ i < 12, ‖z-ζ^i‖*‖(6:K)‖ ≤ ‖(n:K)‖ ∧ ∃ a b q : K,
      z+1 = a*f (flag hr i).x + b*f (flag hr i).u ∧
      ζ*z+(f r-ζ) = a*f (flag hr i).y + b*f (flag hr i).v ∧
      ‖a‖ = 1 ∧ ‖b/a‖*‖(6:K)‖ ≤ ‖(n:K)‖ ∧
      b/a = ((n:K)/6)*q ∧
      ∀ J : Jet K L, (∀ x, J.Good (f x)) → J.Good q := by
  have hr' : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  obtain ⟨t,w,ht,hw,heq,hjet⟩ := active_shift (L:=L) h hn hr' hz hI he
  have hd : ‖z-t‖*‖(6:K)‖ ≤ ‖(n:K)‖ := by
    rw [← heq,add_sub_cancel_left,norm_mul,norm_div]
    have h6 := norm_pos_iff.mpr (by norm_num : (6:K) ≠ 0)
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ h6.ne']
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  obtain ⟨i,hidx,hfit,a,b,hx,hy,ha,hb⟩ :=
    local_flag_at f hf hr hz hI n (active_bound h hn).2 he ht hd
  let F := flag hr i
  let X := z+1
  let Y := ζ*z+(f r-ζ)
  have det : f F.x*f F.v-f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  have h1 : X = a*f F.x+b*f F.u := hx
  have h2 : Y = a*f F.y+b*f F.v := hy
  have ha' : a = X*f F.v - Y*f F.u := by
    rw [h1,h2]
    linear_combination -a*det
  have hb' : b = -wedge f r ζ z F := by
    change b = -(X*f F.y-Y*f F.x)
    rw [h1,h2]
    linear_combination -b*det
  have ht' : t = ζ^i := by
    have htest := difference f r ζ (ζ^i) t F (fits f hr hz i)
    rw [show wedge f r ζ t F = 0 from hfit] at htest
    have hne : f F.y-ζ*f F.x ≠ 0 := sub_ne_zero.mpr
      (Ne.symm (sub_ne_zero.mp (slope f hr hz F hfit)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp htest.symm).resolve_right hne)
  refine ⟨i,hidx,by rwa [← ht'],a,b,w*(ζ*f F.x-f F.y)/a,hx,hy,ha,hb,?_,?_⟩
  · rw [hb',difference f r ζ t z F hfit,← heq]
    ring
  · intro J hJ
    obtain ⟨_,hw',hz'⟩ := hjet J (hJ r)
    have hζ := good_zeta hr' (hJ r) hz
    have hX : J.Good X := hz'.add J.good_one
    have hsub (x y : K) (h1 : J.Good x) (h2 : J.Good y) : J.Good (x-y) := by
      rw [sub_eq_add_neg]; exact h1.add h2.neg
    have hY : J.Good Y := (hζ.mul hz').add (hsub _ _ (hJ r) hζ)
    have haa : J.Good a := by
      rw [ha']
      exact hsub _ _ (hX.mul (hJ _)) (hY.mul (hJ _))
    exact good_div_unit (hw'.mul (hsub _ _ (hζ.mul (hJ _)) (hJ _))) haa ha

end Erdos364.Jet
