import JSP300.Eta
import JSP300.JetWild
import JSP300.JetFraction

namespace Erdos364.Jet
open IsUltrametricDist Erdos364.Directions Polynomial
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {u r z I ζ : K} {p n : ℕ}

omit [IsUltrametricDist K] in
lemma small_mul {b : K} {m : ℝ} (hu : ‖u‖ ≤ m) (hd : ‖J.D u‖ ≤ m)
    (hb : J.Good b) : ‖J.D (u*b)‖ ≤ m := by
  have hb' : ‖J.D b‖ ≤ 1 := by simpa using hb.2
  have h1 := (J.mul u b).trans ((mul_le_of_le_one_right (norm_nonneg _) hb.1).trans hu)
  have h2 : ‖J.f u * J.D b‖ ≤ m := by
    rw [norm_mul,J.iso]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans hu
  have h3 : ‖J.f b * J.D u‖ ≤ m := by
    rw [norm_mul,J.iso]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.1).trans hd
  have h4 := (norm_add_le_max _ _).trans (max_le h1 h3)
  simpa only [sub_add_cancel] using (norm_add_le_max _ _).trans (max_le h4 h2)

theorem sixth_good (hz : ‖z‖ = 1) (h6 : ‖(6:K)‖ = 1)
    (hy : J.Good (z^6)) : J.Good z := by
  let P : K[X] := X^6-C (z^6)
  have hd : ‖eval z (derivative P)‖ = 1 := by
    simp [P,derivative_pow,norm_mul,norm_pow,h6,hz]
  apply good_root hz.le (show eval z P = 0 by simp [P]) hd
    (X^6-C (⟨z^6,hy⟩:J.integral))
  simp [P]

omit [IsUltrametricDist K] in
theorem auxiliary (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ∃ u : K, u^2 = (↑((n-1)*(n+1)):K) ∧ z^6 = I*(n-u) ∧
      z^24-1 = u*(4*(n:K)*(z^6)^2) := by
  refine ⟨n+I*z^6,?_,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_sub hn.le,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    linear_combination z^12*hi - he
  · linear_combination z^6*hi
  · linear_combination (z^12+1-2*I*n*z^6)*he - 4*n^2*z^12*hi

variable [CharZero K]

theorem inactive_z (h : Triple n) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hpn : ¬p ∣ n) (hr : r^2 = 3) (hg : J.Good r) (hi : I^2 = -1)
    (hgi : J.Good I) (he : z^12-1 = 2*I*n*z^6) :
    ‖z‖ = 1 ∧ ‖J.D z‖*(if p=3 then ‖r‖ else 1) ≤ 1 := by
  have hne : p ≠ 2 := by
    intro he2
    apply hpn
    rw [he2]
    exact dvd_trans (by decide : 2 ∣ 4) h.four
  have h2 : ‖(2:K)‖ = 1 := by
    simpa using coprime_unit ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)) hsmall
  have hn : J.Good n := natCast_mem J.integral _
  have htwo : J.Good 2 := ofNat_mem J.integral 2
  have hz := cover_unit ((htwo.mul hgi).mul hn).1 he
  obtain ⟨u,hu,huy,heq⟩ := auxiliary h.big hi he
  have hgu := good_eta J h hp hsmall h2 hu
  have hy : J.Good (z^6) := by
    rw [huy,sub_eq_add_neg]; exact hgi.mul (hn.add hgu.neg)
  refine ⟨hz,?_⟩
  split
  · rename_i ep; subst p
    have hp' : ‖(3:K)‖ < 1 := by simpa using hsmall
    obtain ⟨hu3,hdu⟩ := eta_three h hpn hr hg hp' hu
    have h3 : ‖(3:K)‖ ≤ ‖r‖ := by
      rw [← hr,norm_pow,sq]
      exact mul_le_of_le_one_right (norm_nonneg _) hg.1
    have h4 : J.Good 4 := ofNat_mem J.integral 4
    have hb := (h4.mul hn).mul (show J.Good ((z^6)^2) by rw [sq]; exact hy.mul hy)
    apply wild hr hg hp' hz
    · rw [heq,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb.1).trans hu3
    · rw [heq]
      exact small_mul (hu3.trans h3) hdu hb
  · rename_i hne3
    have h3 : ‖(3:K)‖ = 1 := by
      simpa using coprime_unit ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hne3)) hsmall
    have h6 : ‖(6:K)‖ = 1 := by rw [show (6:K)=2*3 by norm_num,norm_mul,h2,h3,one_mul]
    simpa using (sixth_good hz h6 hy).2

theorem inactive_estimate (h : Triple n) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hpn : ¬p ∣ n) (hr : r^2 = 3) (hg : J.Good r) (hq : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖inactiveRatio r ζ z‖ ≤ 1 ∧
      ‖J.D (inactiveRatio r ζ z)‖*(if p=3 then ‖r‖ else 1) ≤ 1 := by
  have hζ := good_zeta hr hg hq
  have hgi : J.Good I := good_target hζ (primitive (by norm_num) (by norm_num) hr hq)
    (by rw [show 12=2*6 by rfl,pow_mul,hi]; norm_num)
  obtain ⟨hz,hd⟩ := inactive_z h hp hsmall hpn hr hg hi hgi he
  have hr0 : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  exact inactive_ratio hr hq hz (by split <;> positivity)
    (by split; exact hg.1; exact le_rfl) hg hζ hd

end Erdos364.Jet
