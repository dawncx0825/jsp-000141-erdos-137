import JSP300.Inactive

/- Local versions of the estimates in Erdos364.Jet.Eta and Inactive.
The only restriction for p ≥ 5 concerns divisibility of the neighbours.
For p = 3 both cases allow an arbitrary valuation at the centre. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.Jet Erdos364.Directions IsUltrametricDist Polynomial
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {u r z I ζ : K} {p n : ℕ}

theorem etaBound {a : ℕ} (hd : p^2 ∣ a) (hu : u^2 = (a:K)) : ‖u‖ ≤ ‖(p:K)‖ := by
  obtain ⟨b,hb⟩ := hd
  have h2 : ‖u‖^2 ≤ ‖(p:K)‖^2 := by
    rw [← norm_pow,hu,hb,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one K b)
  nlinarith [norm_nonneg (p:K)]

variable [CharZero K]

theorem sixthLoss (hz : ‖z‖ = 1) (hy : J.Good (z^6)) :
    ‖J.D z‖ * ‖(6:K)‖ ≤ 1 := by
  have ht := tracks_poly (J:=J) hz.le (X^6)
  simp only [Polynomial.map_pow,map_X,eval_pow,eval_X] at ht
  have h := ht.solve hy
  rw [norm_mul,J.iso] at h
  rw [mul_comm]
  simpa [derivative_pow,norm_mul,norm_pow,hz] using h

theorem goodOdd (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (h2 : ‖(2:K)‖ = 1) (hs : p ∣ (n-1)*(n+1) → p^2 ∣ (n-1)*(n+1))
    (hu : u^2 = (↑((n-1)*(n+1)):K)) : J.Good u := by
  have hunt : ‖u‖ ≤ 1 := by
    have hh : ‖u‖^2 ≤ 1 := by rw [← norm_pow,hu]; exact norm_natCast_le_one _ _
    nlinarith
  refine ⟨hunt,?_⟩
  rw [sub_zero]
  by_cases hd : p ∣ (n-1)*(n+1)
  · have hg : J.Good p := natCast_mem J.integral _
    have hdp : ‖J.D (p:K)‖ ≤ 1 := by simpa using hg.2
    have hh := scalar_nat hp hsmall (norm_nonneg _) hsmall.le
      (mul_le_of_le_one_left (norm_nonneg _) hdp) ((n-1)*(n+1))
    rw [← hu] at hh
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (show (p:K) ≠ 0 by exact_mod_cast hp.ne_zero))
    rw [one_mul]
    exact (square_loss h2 (norm_nonneg _) hsmall.le hh).trans (etaBound (hs hd) hu)
  · have hunit := coprime_unit (hp.coprime_iff_not_dvd.mpr hd).symm hsmall
    have hg : J.Good (u^2) := by rw [hu]; exact natCast_mem J.integral _
    have hh : ‖J.D (u^2)‖*1 ≤ ‖u^2‖ := by
      rw [mul_one,show ‖u^2‖ = 1 by rw [hu,hunit]]
      simpa using hg.2
    simpa using (square_loss h2 zero_le_one le_rfl hh).trans hunt

theorem goodLarge (hnat : 1 < n) (hp : p.Prime) (h5 : 5 ≤ p) (hsmall : ‖(p:K)‖ < 1)
    (hs : p ∣ (n-1)*(n+1) → p^2 ∣ (n-1)*(n+1)) (hi : I^2 = -1)
    (hgi : J.Good I) (he : z^12-1 = 2*I*n*z^6) : ‖z‖ = 1 ∧ J.Good z := by
  have h2 : ‖(2:K)‖ = 1 := by
    simpa using coprime_unit ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)) hsmall
  have h3 : ‖(3:K)‖ = 1 := by
    simpa using coprime_unit ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)) hsmall
  have h6 : ‖(6:K)‖ = 1 := by rw [show (6:K)=2*3 by norm_num,norm_mul,h2,h3,one_mul]
  have hn : J.Good n := natCast_mem J.integral _
  have htwo : J.Good 2 := ofNat_mem J.integral 2
  have hz := cover_unit ((htwo.mul hgi).mul hn).1 he
  obtain ⟨u,hu,huy,_⟩ := auxiliary hnat hi he
  refine ⟨hz,sixth_good hz h6 ?_⟩
  rw [huy,sub_eq_add_neg]
  exact hgi.mul (hn.add (goodOdd hp hsmall h2 hs hu).neg)

omit [CharZero K] in
theorem threeScalar (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(3:K)‖ < 1)
    (a : ℕ) : ‖J.D (a:K)‖*‖r‖ ≤ ‖(a:K)‖ := by
  have hD : ‖J.D r‖*‖r‖ ≤ ‖r‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by simpa using hg.2)
  have hD3 : ‖J.D ((3:ℕ):K)‖*‖r‖ ≤ ‖((3:ℕ):K)‖ := by
    simpa [← sq,hr] using scalar_product (norm_nonneg _) hg.1 hD hD
  exact scalar_nat Nat.prime_three (by simpa using hp) (norm_nonneg _) hg.1 hD3 a

theorem atThree (hnat : 1 < n) (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(3:K)‖ < 1)
    (hi : I^2 = -1) (hgi : J.Good I) (he : z^12-1 = 2*I*n*z^6) :
    ‖z‖ = 1 ∧ ‖J.D z‖*(if 3 ∣ n then ‖r‖ else ‖(3:K)‖) ≤ 1 := by
  have hp' : ‖((3:ℕ):K)‖ < 1 := by simpa using hp
  have h2 : ‖(2:K)‖ = 1 := by simpa using coprime_unit (by decide : Nat.Coprime 2 3) hp'
  have hn : J.Good n := natCast_mem J.integral _
  have htwo : J.Good 2 := ofNat_mem J.integral 2
  have hz := cover_unit ((htwo.mul hgi).mul hn).1 he
  obtain ⟨u,hu,huy,heq⟩ := auxiliary hnat hi he
  have hrp : 0 < ‖r‖ := norm_pos_iff.mpr (by intro e; rw [e] at hr; norm_num at hr)
  have hrr : ‖r‖*‖r‖ = ‖(3:K)‖ := by rw [← sq,← norm_pow,hr]
  refine ⟨hz,?_⟩
  split
  · rename_i hd
    have hgu : J.Good u := goodOdd Nat.prime_three hp' h2 (by
      intro h; rcases Nat.prime_three.dvd_mul.mp h with h|h <;> omega) hu
    have hy : J.Good (z^6) := by rw [huy,sub_eq_add_neg]; exact hgi.mul (hn.add hgu.neg)
    have h4 : J.Good 4 := ofNat_mem J.integral 4
    have hb := (hgu.mul h4).mul (show J.Good ((z^6)^2) by rw [sq]; exact hy.mul hy)
    have hs : ‖(n:K)‖ ≤ ‖(3:K)‖ := by
      obtain ⟨b,hb⟩ := hd
      rw [hb,Nat.cast_mul,norm_mul,Nat.cast_ofNat]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K b)
    have hd' : ‖J.D (n:K)‖ ≤ ‖r‖ := le_of_mul_le_mul_right
      ((threeScalar hr hg hp n).trans (by rw [hrr]; exact hs)) hrp
    rw [show u*(4*(n:K)*(z^6)^2) = (n:K)*(u*4*(z^6)^2) by ring] at heq
    apply wild hr hg hp hz
    · rw [heq,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb.1).trans hs
    · rw [heq]
      exact small_mul (hs.trans (by rw [← hrr]; exact mul_le_of_le_one_right hrp.le hg.1)) hd' hb
  · rename_i hd
    have ha : 3 ∣ (n-1)*(n+1) := by
      rcases (show 3 ∣ n-1 ∨ 3 ∣ n+1 by omega) with h|h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    have hu3 : ‖u‖ ≤ ‖r‖ := by
      obtain ⟨b,hb⟩ := ha
      have hu' : ‖u‖^2 ≤ ‖r‖^2 := by
        rw [← norm_pow,hu,hb,Nat.cast_mul,norm_mul,Nat.cast_ofNat,← norm_pow,hr]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K b)
      nlinarith
    have hs := threeScalar hr hg hp ((n-1)*(n+1))
    rw [← hu] at hs
    have hgu : J.Good u := by
      refine ⟨hu3.trans hg.1,?_⟩
      rw [sub_zero]
      apply le_of_mul_le_mul_right _ hrp
      rw [one_mul]
      exact (square_loss h2 hrp.le hg.1 hs).trans hu3
    have h6 : ‖(6:K)‖ = ‖(3:K)‖ := by rw [show (6:K)=2*3 by norm_num,norm_mul,h2,one_mul]
    rw [← h6]
    apply sixthLoss hz
    rw [huy,sub_eq_add_neg]
    exact hgi.mul (hn.add hgu.neg)

end Erdos137.Relative
#print axioms Erdos137.Relative.goodLarge
#print axioms Erdos137.Relative.atThree
