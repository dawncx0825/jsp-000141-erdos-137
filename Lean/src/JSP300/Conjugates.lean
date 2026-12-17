import JSP300.Orbit

namespace Erdos364.Orbit

variable {K : Type*} [Field K] [CharZero K] {r ζ z w I : K} {n : ℕ}
  {S : Type*} [SetLike S K] [SubfieldClass S K] {s : S}

omit [CharZero K] in
theorem coord_eq (h : z^12 ≠ 1) : coord r ζ z = ζ - (2*ζ-r)/(z+1) := by
  have hne := denom h
  unfold coord
  field_simp
  ring

omit [CharZero K] in
lemma invert_eq (he : w^12-1=2*(-I)*n*w^6) :
    (w⁻¹)^12-1=2*I*n*(w⁻¹)^6 := by
  have hw := nonzero he
  rw [inv_pow,inv_pow]
  field_simp
  linear_combination -he

theorem shifted {a b : K} (hr : r^2=3) (hz : ζ^2-r*ζ+1=0) (hI : I^2 = -1)
    (hn : 0 < n) (he : z^12-1=2*I*n*z^6) (hs : r ∈ s) (hq : coord r ζ z ∈ s)
    (hIζ : I=2*ζ-r) (ha : a^2 = 3) (hb : 2*b-a=I)
    (he' : w^12-1=2*I*n*w^6) :
    coord a b w ∈ s := by
  have h := orbit_mem hr hz hI hn he he' hs hq
  have ho := off_target hI hn he'
  have hba : b-ζ ∈ s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hr.symm) with h|h
    · rw [show b-ζ=0 by linear_combination (hb+hIζ+h)/2]
      exact zero_mem s
    · rw [show b-ζ= -r by linear_combination (hb+hIζ+h)/2]
      exact neg_mem hs
  rw [show coord a b w = coord r ζ w+(b-ζ) by
    rw [coord_eq ho,coord_eq ho,hb,← hIζ]; ring]
  exact add_mem h hba

theorem conjugate_mem (hr : r^2=3) (hz : ζ^2-r*ζ+1=0) (hI : I^2 = -1)
    (hn : 0 < n) (he : z^12-1=2*I*n*z^6) (hs : r ∈ s) (hq : coord r ζ z ∈ s)
    (hIζ : I=2*ζ-r) (σ : K →+* K) : σ (coord r ζ z) ∈ s := by
  have h2 : σ 2 = 2 := by rw [show (2:K)=1+1 by ring,map_add,map_one]
  have ha : (σ r)^2=3 := by rw [← map_pow,hr,show (3:K)=2+1 by ring,map_add,map_one,h2]
  have hb : (σ I)^2=I^2 := by rw [← map_pow,hI,map_neg,map_one]
  have hi : σ I = 2*σ ζ-σ r := by rw [hIζ,map_sub,map_mul,h2]
  have he' : (σ z)^12-1=2*σ I*n*(σ z)^6 := by
    simpa [h2] using congrArg σ he
  have heq : σ (coord r ζ z) = coord (σ r) (σ ζ) (σ z) := by simp [coord]
  rw [heq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h|h
  · rw [h] at hi he'
    exact shifted hr hz hI hn he hs hq hIζ ha hi.symm he'
  · rw [h] at hi he'
    have hneg : (-I)^2 = -1 := by rw [neg_sq,hI]
    have hm := shifted hr hz hI hn he hs hq hIζ ha
      (show 2*(σ r-σ ζ)-σ r = I by linear_combination hi) (invert_eq he')
    have hx : coord (σ r) (σ r-σ ζ) (σ z)⁻¹ = coord (σ r) (σ ζ) (σ z) := by
      rw [inverse (off_target hneg hn he') (nonzero he'),coord_eq (off_target hneg hn he'),
        coord_eq (off_target hneg hn he')]
      ring
    rwa [hx] at hm

end Erdos364.Orbit
