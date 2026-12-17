import JSP300.Directions
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Tactic.FieldSimp

namespace Erdos364.Orbit
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {r ζ z w I : K} {n : ℕ}

def coord (r ζ z : K) := (ζ*z+r-ζ)/(z+1)

omit [CharZero K] in
lemma nonzero (he : z^12-1=2*I*n*z^6) : z ≠ 0 := by
  intro h
  rw [h] at he
  norm_num at he

lemma off_target (hI : I^2 = -1) (hn : 0 < n)
    (he : z^12-1=2*I*n*z^6) : z^12 ≠ 1 := by
  have hi : I ≠ 0 := by intro e; rw [e] at hI; norm_num at hI
  have hz := nonzero he
  have hne : 2*I*n*z^6 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hi) (by exact_mod_cast hn.ne')) (pow_ne_zero _ hz)
  exact sub_ne_zero.mp (he ▸ hne : z^12-1 ≠ 0)

omit [CharZero K] in
lemma denom (h : z^12 ≠ 1) : z+1 ≠ 0 := by
  intro e
  rw [eq_neg_of_add_eq_zero_left e] at h
  norm_num at h

omit [CharZero K] in
lemma inverse (h : z^12 ≠ 1) (hne : z ≠ 0) :
    coord r ζ z⁻¹ = r - coord r ζ z := by
  have h1 := denom h
  have h2 : z⁻¹+1 ≠ 0 := denom (by rwa [inv_pow,Ne,inv_eq_one])
  unfold coord
  rw [div_eq_iff h2]
  field_simp
  ring

lemma rotate (hr : r^2 = 3) (hz : ζ^2-r*ζ+1=0) (h : z^12 ≠ 1) :
    coord r ζ (ζ*z) = ((r+1)*coord r ζ z-1)/(1+coord r ζ z) := by
  have hp := Directions.primitive (by norm_num) (by norm_num) hr hz
  have hx := denom h
  have hxx : ζ*z+1 ≠ 0 := denom (by rwa [mul_pow,hp.pow_eq_one,one_mul])
  have ht : 1+r-ζ ≠ 0 := by
    intro he
    have h0 : ζ = 1+r := (sub_eq_zero.mp he).symm
    rw [h0] at hz
    have h2 : (1:K) = 0 := by linear_combination (2-r)*hz+hr
    exact one_ne_zero h2
  have hd : 1+coord r ζ z ≠ 0 := by
    have hy : (1+coord r ζ z)*(z+1) = (1+r-ζ)*(ζ*z+1) := by
      unfold coord
      rw [add_mul,div_mul_cancel₀ _ hx]
      linear_combination z*hz
    exact left_ne_zero_of_mul (by rw [hy]; exact mul_ne_zero ht hxx)
  rw [eq_div_iff hd]
  unfold coord
  field_simp
  linear_combination (z*(ζ*z+r-ζ)+(z+1))*hz

variable {S : Type*} [SetLike S K] [SubfieldClass S K] {s : S}

lemma turns (hr : r^2=3) (hz : ζ^2-r*ζ+1=0) (h : z^12 ≠ 1)
    (hs : r ∈ s) (hq : coord r ζ z ∈ s) (j : ℕ) : coord r ζ (ζ^j*z) ∈ s := by
  have hp := Directions.primitive (by norm_num) (by norm_num) hr hz
  induction j with
  | zero => simpa
  | succ j ih =>
    have hj : (ζ^j*z)^12 ≠ 1 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm j,pow_mul,hp.pow_eq_one,one_pow,one_mul]
      exact h
    rw [pow_succ',mul_assoc,rotate hr hz hj]
    exact div_mem (sub_mem (mul_mem (add_mem hs (one_mem s)) ih) (one_mem s)) (add_mem (one_mem s) ih)

omit [CharZero K] in
theorem split (he : z^12-1=2*I*n*z^6) (he' : w^12-1=2*I*n*w^6) :
    w^6 = z^6 ∨ (w*z)^6 = -1 := by
  have h : (w^6-z^6)*((w*z)^6+1) = 0 := by
    linear_combination z^6*he' - w^6*he
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem orbit_mem (hr : r^2=3) (hz : ζ^2-r*ζ+1=0) (hI : I^2 = -1)
    (hn : 0 < n) (he : z^12-1=2*I*n*z^6) (he' : w^12-1=2*I*n*w^6)
    (hs : r ∈ s) (hq : coord r ζ z ∈ s) : coord r ζ w ∈ s := by
  have hp := Directions.primitive (by norm_num) (by norm_num) hr hz
  have h := off_target hI hn he
  have hne := nonzero he
  rcases split he he' with e|e
  · have ht : (w/z)^12 = 1 := by
      rw [show 12=6*2 by rfl,pow_mul,div_pow,e,div_self (pow_ne_zero _ hne),one_pow]
    obtain ⟨j,_,hj⟩ := hp.eq_pow_of_pow_eq_one ht
    rw [← (eq_div_iff hne).mp hj]
    exact turns hr hz h hs hq j
  · have ht : (w*z)^12 = 1 := by rw [show 12=6*2 by rfl,pow_mul,e]; norm_num
    obtain ⟨j,_,hj⟩ := hp.eq_pow_of_pow_eq_one ht
    have hq' : coord r ζ z⁻¹ ∈ s := by rw [inverse h hne]; exact sub_mem hs hq
    have heq : ζ^j*z⁻¹ = w := by rw [hj,mul_inv_cancel_right₀ hne]
    rw [← heq]
    exact turns hr hz (by rwa [inv_pow,Ne,inv_eq_one]) hs hq' j

end
end Erdos364.Orbit
