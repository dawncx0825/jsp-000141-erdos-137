import JSP300.Directions

namespace Erdos364.Directions

variable {R K : Type*} [CommRing R] [Field K]

def cofactor (z t : R) : R :=
  (z+t)*(z^2+z*t+t^2)*(z^2-z*t+t^2)*(z^6+t^6)

lemma factor (z t : R) : (z-t)*cofactor z t = z^12-t^12 := by
  unfold cofactor; ring

lemma image_cofactor (f : R →+* K) {z t : R} (he : f z = f t) :
    f (cofactor z t) = 2*2*3*(f z)^11 := by
  simp only [cofactor,map_mul,map_add,map_sub,map_pow,← he]
  ring

/-- A character of the local integral ring into a residue field of
characteristic prime to 6 singles out exactly one target. The cofactor
is a residue unit. No assumption of distinct reductions is needed. -/
theorem simple_root (f : R →+* K) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    {r ζ z : R} (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0) (h12 : ζ^12 = 1)
    (hz : (f z)^12 = 1) :
    ∃ i < 12, f z = f (ζ^i) ∧
      (∀ j < 12, f z = f (ζ^j) → j = i) ∧
      f (cofactor z (ζ^i)) ≠ 0 ∧
      (z-ζ^i)*cofactor z (ζ^i) = z^12-1 := by
  have hw : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  have hq : (f ζ)^2-f r*f ζ+1 = 0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_zero] using congrArg f hζ
  have hp := primitive h2 h3 hw hq
  obtain ⟨i,hi,hi'⟩ := hp.eq_pow_of_pow_eq_one hz
  have he : f z = f (ζ^i) := by rw [map_pow,hi']
  refine ⟨i,hi,he,?_,?_,?_⟩
  · intro j hj hj'
    apply hp.pow_inj hj hi
    rw [hi',← map_pow,hj']
  · rw [image_cofactor f he]
    have hne : f z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) (pow_ne_zero _ hne)
  · rw [factor,← pow_mul,Nat.mul_comm,pow_mul,h12,one_pow]

theorem slope (f : R →+* K) {r : R} (hr : r^2 = 3)
    {ζ t : K} (hz : ζ^2-f r*ζ+1 = 0) (F : Flag R)
    (hw : wedge f r ζ t F = 0) : ζ*f F.x - f F.y ≠ 0 := by
  intro h
  have hr' : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  have hd : (2*ζ-f r)^2 = -1 := by linear_combination 4*hz + hr'
  have hd' : 2*ζ-f r ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  unfold wedge at hw
  have h0 : (2*ζ-f r)*f F.x = 0 := by linear_combination hw+(t+1)*h
  have hx := (mul_eq_zero.mp h0).resolve_left hd'
  have hy : f F.y = 0 := by simpa [hx] using h
  have hd1 := congrArg f F.det
  simp [hx,hy] at hd1

lemma difference (f : R →+* K) (r : R) (ζ t z : K) (F : Flag R)
    (hw : wedge f r ζ t F = 0) :
    wedge f r ζ z F = (z-t)*(f F.y-ζ*f F.x) := by
  unfold wedge at *
  linear_combination hw

end Erdos364.Directions
