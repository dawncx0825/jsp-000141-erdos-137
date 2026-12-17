import JSP300.SimpleRoot
import JSP300.Proximity

namespace Erdos364.Directions
open IsUltrametricDist

variable {R K : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K]
variable {r : R} {ζ z : K}

private lemma add1 {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a+b‖ ≤ 1 :=
  (norm_add_le_max a b).trans (max_le ha hb)

private lemma sub1 {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a-b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact add1 ha (by rwa [norm_neg])

omit [IsUltrametricDist K] in
private lemma mul1 {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

/-- Local flag coordinates of the split point, uniformly including 2 and 3. -/
theorem local_flag_at [CharZero K] (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (hr : r^2 = 3)
    (hz : ζ^2 - f r*ζ + 1 = 0) {I : K} (hI : I^2 = -1)
    (n : ℕ) (hn : ‖(n:K)‖ < ‖(6:K)‖)
    (he : z^12-1 = 2*I*n*z^6)
    {t : K} (ht : t^12 = 1) (hd : ‖z-t‖*‖(6:K)‖ ≤ ‖(n:K)‖) :
    ∃ i < 12, wedge f r ζ t (flag hr i) = 0 ∧ ∃ a b : K,
      z+1 = a*f (flag hr i).x + b*f (flag hr i).u ∧
      ζ*z+(f r-ζ) = a*f (flag hr i).y + b*f (flag hr i).v ∧
      ‖a‖ = 1 ∧ ‖b/a‖*‖(6:K)‖ ≤ ‖(n:K)‖ := by
  have h3 : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  have hζ := primitive (by norm_num) (by norm_num) h3 hz
  have hu : ‖ζ‖ ≤ 1 := (unit_norm (by decide) hζ.pow_eq_one).le
  have hi : ‖I‖ = 1 := unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)
  have h2 : ‖(2:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have h0 : ‖z‖ = 1 := cover_unit (mul1 (mul1 h2 hi.le) (norm_natCast_le_one K n)) he
  obtain ⟨i,hidx,hfit⟩ := all_targets f hr hz ht
  let F := flag hr i
  let X := z+1
  let Y := ζ*z+(f r-ζ)
  let a := X*f F.v-Y*f F.u
  let b := Y*f F.x-X*f F.y
  have hdet : f F.x*f F.v-f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  have hx : X = a*f F.x + b*f F.u := by
    unfold a b
    linear_combination -X*hdet
  have hy : Y = a*f F.y + b*f F.v := by
    unfold a b
    linear_combination -Y*hdet
  have hb : ‖b‖*‖(6:K)‖ ≤ ‖(n:K)‖ := by
    have hbe : b = -wedge f r ζ z F := by unfold wedge b X Y; ring
    rw [hbe,norm_neg,difference f r ζ t z F hfit,norm_mul]
    have hl : ‖f F.y - ζ*f F.x‖ ≤ 1 := sub1 (hf _) (mul1 hu (hf _))
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hl)
      (norm_nonneg _)).trans hd
  have hb' : ‖b‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (6:K))
    rw [one_mul]
    exact hb.trans_lt hn
  have ha : ‖a‖ ≤ 1 := sub1 (mul1 (add1 h0.le norm_one.le) (hf _))
    (mul1 (add1 (mul1 hu h0.le) (sub1 (hf _) hu)) (hf _))
  have hdiff : ‖f r-2*ζ‖ = 1 := by
    have hh : (f r-2*ζ)^2 = -1 := by linear_combination h3+4*hz
    exact unit_norm (n:=4) (by decide)
      (by rw [show 4=2*2 by rfl,pow_mul,hh]; norm_num)
  have ha' : ‖a‖ = 1 := by
    apply le_antisymm ha
    have heq : f r-2*ζ = a*(f F.y-ζ*f F.x)+b*(f F.v-ζ*f F.u) := by
      calc
        _ = Y - ζ*X := by unfold Y X; ring
        _ = _ := by rw [hy,hx]; ring
    have hbound (u v : R) (d : K) : ‖d*(f u-ζ*f v)‖ ≤ ‖d‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (sub1 (hf _) (mul1 hu (hf _)))
    rw [heq] at hdiff
    have hmax : 1 ≤ max ‖a‖ ‖b‖ := hdiff.ge.trans
      ((norm_add_le_max _ _).trans (max_le_max (hbound _ _ _) (hbound _ _ _)))
    exact (le_max_iff.mp hmax).resolve_right hb'.not_ge
  exact ⟨i,hidx,hfit,a,b,hx,hy,ha',by rwa [norm_div,ha',div_one]⟩

theorem local_flag [CharZero K] (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (hr : r^2 = 3)
    (hz : ζ^2 - f r*ζ + 1 = 0) {I : K} (hI : I^2 = -1)
    (n : ℕ) (hn : ‖(n:K)‖ < ‖(6:K)‖)
    (he : z^12-1 = 2*I*n*z^6) :
    ∃ i < 12, ∃ a b : K,
      z+1 = a*f (flag hr i).x + b*f (flag hr i).u ∧
      ζ*z+(f r-ζ) = a*f (flag hr i).y + b*f (flag hr i).v ∧
      ‖a‖ = 1 ∧ ‖b/a‖*‖(6:K)‖ ≤ ‖(n:K)‖ := by
  have h3 : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  have hζ := primitive (by norm_num) (by norm_num) h3 hz
  have hu : ‖ζ‖ ≤ 1 := (unit_norm (by decide) hζ.pow_eq_one).le
  have hi : ‖I‖ = 1 := unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)
  have h2 : ‖(2:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have h0 : ‖z‖ = 1 := cover_unit (mul1 (mul1 h2 hi.le) (norm_natCast_le_one K n)) he
  obtain ⟨t,ht,hd⟩ := active_distance hζ hI h0 he
  obtain ⟨i,hidx,_,hab⟩ := local_flag_at f hf hr hz hI n hn he ht hd
  exact ⟨i,hidx,hab⟩

end Erdos364.Directions
