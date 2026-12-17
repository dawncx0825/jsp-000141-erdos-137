import JSP300.Jet
import JSP300.Active

namespace Erdos364.Jet
open IsUltrametricDist

variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y r : K} {σ : ℝ}

omit [IsUltrametricDist K] in
private lemma scaled_add {a b : L} {s : ℝ} (hs : 0 ≤ σ)
    (ha : ‖a‖ * σ ≤ s) (hb : ‖b‖ * σ ≤ s) : ‖a + b‖ * σ ≤ s := by
  apply (mul_le_mul_of_nonneg_right (norm_add_le_max a b) hs).trans
  rw [max_mul_of_nonneg _ _ hs]
  exact max_le ha hb

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma scaled_err (J : Jet K L) (hs : σ ≤ 1) (x y : K) :
    ‖J.D (x*y) - J.f x*J.D y - J.f y*J.D x‖ * σ ≤ ‖x‖ * ‖y‖ :=
  (mul_le_of_le_one_right (norm_nonneg _) hs).trans (J.mul x y)

omit [IsUltrametricDist K] in
private lemma scaled_mul {X Y : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y)
    (hdx : ‖J.D x‖ * σ ≤ X) (hdy : ‖J.D y‖ * σ ≤ Y) :
    ‖J.D (x*y)‖ * σ ≤ X * Y := by
  have hm := (J.scaled_err hs' x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h1 : ‖J.f x*J.D y‖ * σ ≤ X * Y := by
    rw [norm_mul,J.iso,mul_assoc]
    exact mul_le_mul hx hdy (mul_nonneg (norm_nonneg _) hs) ((norm_nonneg _).trans hx)
  have h2 : ‖J.f y*J.D x‖ * σ ≤ X * Y := by
    rw [norm_mul,J.iso,mul_assoc,mul_comm X Y]
    exact mul_le_mul hy hdx (mul_nonneg (norm_nonneg _) hs) ((norm_nonneg _).trans hy)
  simpa only [sub_add_cancel] using scaled_add hs (scaled_add hs hm h2) h1

omit [IsUltrametricDist K] in
theorem scalar_mul (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hdx : ‖J.D x‖ * σ ≤ ‖x‖) (hy : J.Good y) :
    ‖J.D (x*y)‖ * σ ≤ ‖x‖ := by
  have hdy := hy.2
  rw [sub_zero] at hdy
  simpa only [mul_one] using scaled_mul hs hs' le_rfl hy.1 hdx
    ((mul_le_of_le_one_right (norm_nonneg _) hs').trans hdy)

omit [IsUltrametricDist K] in
theorem scalar_product (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hdx : ‖J.D x‖ * σ ≤ ‖x‖) (hdy : ‖J.D y‖ * σ ≤ ‖y‖) :
    ‖J.D (x*y)‖ * σ ≤ ‖x*y‖ := by
  rw [norm_mul]
  exact scaled_mul hs hs' le_rfl le_rfl hdx hdy

omit [IsUltrametricDist K] in
theorem scalar_div (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hdx : ‖J.D x‖ * σ ≤ ‖x‖) (hdy : ‖J.D y‖ * σ ≤ ‖y‖) :
    ‖J.D (x/y)‖ * σ ≤ ‖x/y‖ := by
  by_cases hy : y = 0
  · simp [hy,J.D_zero]
  let z := x/y
  have hzy : z*y = x := div_mul_cancel₀ _ hy
  have hm := J.scaled_err hs' z y
  have h1 : ‖J.f z*J.D y‖ * σ ≤ ‖z‖ * ‖y‖ := by
    rw [norm_mul,J.iso,mul_assoc]
    exact mul_le_mul_of_nonneg_left hdy (norm_nonneg _)
  have h2 : ‖J.D (z*y)‖ * σ ≤ ‖z‖ * ‖y‖ := by rw [← norm_mul,hzy]; exact hdx
  have h3 : ‖-(J.f y*J.D z)‖ * σ ≤ ‖z‖ * ‖y‖ := by
    have h4 := scaled_add hs (scaled_add hs hm h1)
      (show ‖-J.D (z*y)‖ * σ ≤ ‖z‖ * ‖y‖ by rwa [norm_neg])
    convert h4 using 3
    ring
  rw [norm_neg,norm_mul,J.iso,mul_assoc,mul_comm ‖z‖] at h3
  exact le_of_mul_le_mul_left h3 (norm_pos_iff.mpr hy)

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma from_integral (hg : J.Good x) (h : σ ≤ ‖x‖) :
    ‖J.D x‖ * σ ≤ ‖x‖ := by
  have hd := hg.2
  rw [sub_zero] at hd
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hd)

theorem scalar_nat {p : ℕ} (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hdp : ‖J.D (p:K)‖ * σ ≤ ‖(p:K)‖)
    (n : ℕ) : ‖J.D (n:K)‖ * σ ≤ ‖(n:K)‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0,J.D_zero]
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at h0)
      have hlt := lt_mul_of_one_lt_left hk hp.one_lt
      rw [Nat.cast_mul]
      exact scalar_product hs hs' hdp (ih k hlt)
    · have hu := Directions.coprime_unit (hp.coprime_iff_not_dvd.mpr hd).symm hsmall
      exact from_integral (natCast_mem J.integral n) (hs'.trans hu.ge)

private theorem scalar_sixth {p : ℕ} (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hdp : ‖J.D (p:K)‖ * σ ≤ ‖(p:K)‖)
    (n : ℕ) : ‖J.D ((n:K)/6)‖ * σ ≤ ‖(n:K)/6‖ := by
  have h := scalar_nat hp hsmall hs hs' hdp
  simpa using scalar_div hs hs' (h n) (h 6)

/-- A logarithmic derivative bound with the ordinary prime as loss.
Sharper bounds for both ramified primes follow below. -/
theorem scalar_large (J : Jet K L) {p : ℕ} (hp : p.Prime)
    (hsmall : ‖(p:K)‖ < 1) (n : ℕ) :
    ‖J.D ((n:K)/6)‖ * ‖(p:K)‖ ≤ ‖(n:K)/6‖ :=
  scalar_sixth hp hsmall (norm_nonneg _) hsmall.le
    (from_integral (natCast_mem J.integral p) le_rfl) n

/-- At 3, factoring the scalar through the square of the uniformizer
changes the loss from one valuation unit to one half. -/
theorem scalar_three (hr : r^2 = 3) (hg : J.Good r)
    (hp : ‖(3:K)‖ < 1) (n : ℕ) :
    ‖J.D ((n:K)/6)‖ * ‖r‖ ≤ ‖(n:K)/6‖ := by
  have hd := from_integral hg le_rfl
  have h := scalar_product (norm_nonneg _) hg.1 hd hd
  rw [← sq,hr] at h
  apply scalar_sixth Nat.prime_three (by simpa using hp : ‖((3:ℕ):K)‖ < 1) (norm_nonneg _) hg.1 _ n
  simpa using h

/-- An integral factorization 2=(r−1)²(2+r). The derivative of the
square has its own coefficient 2, which removes the dyadic loss. -/
theorem dyadic (hr : r^2 = 3) (hg : J.Good r) : ‖J.D 2‖ ≤ ‖(2:K)‖ := by
  let x := r-1
  let e := 2+r
  have h2 : J.Good 2 := by simpa using (show J.Good ((2:ℕ):K) from natCast_mem J.integral 2)
  have hx : J.Good x := by simpa [x,sub_eq_add_neg] using hg.add J.good_one.neg
  have he : J.Good e := h2.add hg
  have he' : J.Good (2-r) := by simpa [sub_eq_add_neg] using h2.add hg.neg
  have hprod : e*(2-r) = 1 := by unfold e; linear_combination -hr
  have hen : ‖e‖ = 1 := by
    have h := mul_le_of_le_one_right (norm_nonneg e) he'.1
    rw [← norm_mul,hprod,norm_one] at h
    exact le_antisymm he.1 h
  have hq : x*x*e = 2 := by unfold x e; linear_combination r*hr
  have hxn : ‖x*x‖ = ‖(2:K)‖ := by
    calc
      _ = ‖x*x*e‖ := by rw [norm_mul (x*x) e,hen,mul_one]
      _ = _ := by rw [hq]
  have hd := hx.2
  rw [sub_zero] at hd
  have htw : ‖J.f x * J.D x + J.f x * J.D x‖ ≤ ‖x*x‖ := by
    have hcast : J.f 2 = 2 := by rw [show (2:K) = 1+1 by ring,map_add,map_one]; ring
    rw [← two_mul,← hcast,norm_mul,J.iso,hxn]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_bound (by rw [J.iso]; exact hx.1) hd)
  have herr := J.mul x x
  rw [← norm_mul] at herr
  have hdxx : ‖J.D (x*x)‖ * 1 ≤ ‖x*x‖ := by
    rw [mul_one]
    have h := (norm_add_le_max _ _).trans (max_le herr htw)
    rwa [sub_sub,sub_add_cancel] at h
  have h := scalar_mul zero_le_one le_rfl hdxx he
  rwa [hq,mul_one,hxn] at h

theorem scalar_two (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(2:K)‖ < 1) (n : ℕ) :
    ‖J.D ((n:K)/6)‖ ≤ ‖(n:K)/6‖ := by
  have hd : ‖J.D ((2:ℕ):K)‖ * 1 ≤ ‖((2:ℕ):K)‖ := by simpa using dyadic hr hg
  simpa using scalar_sixth Nat.prime_two (by simpa using hp : ‖((2:ℕ):K)‖ < 1)
    zero_le_one le_rfl hd n

end Erdos364.Jet
