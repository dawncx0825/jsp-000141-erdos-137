import JSP300.Active
import JSP300.JetRoot

namespace Erdos364.Jet
open Polynomial Erdos364.Directions IsUltrametricDist

variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L] [CharZero K]
  {J : Jet K L} {r ζ I z : K} {n : ℕ}

theorem good_zeta (hr : r^2 = 3) (hg : J.Good r) (hz : ζ^2-r*ζ+1 = 0) :
    J.Good ζ := by
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  let P : K[X] := X^2 - C r*X + 1
  have hd : ‖eval ζ (derivative P)‖ = 1 := by
    have h : (2*ζ-r)^2 = -1 := by linear_combination 4*hz+hr
    have h' : ‖2*ζ-r‖ = 1 :=
      unit_norm (n:=4) (by decide) (by rw [show 4=2*2 by rfl,pow_mul,h]; norm_num)
    simpa [P,derivative_pow] using h'
  apply good_root (unit_norm (by decide) hζ.pow_eq_one).le
    (show eval ζ P = 0 by simpa [P] using hz) hd
    (X^2-C (⟨r,hg⟩:J.integral)*X+1)
  simp [P]

omit [CharZero K] in
theorem good_target (hz : J.Good ζ) (hζ : IsPrimitiveRoot ζ 12)
    {t : K} (ht : t^12 = 1) : J.Good t := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  exact J.integral.pow_mem hz i

theorem good_h (J : Jet K L) (h : Triple n) (hn : ‖(n:K)‖ < 1) : J.Good ((n:K)/36) := by
  by_cases h3 : 3 ∣ n
  · have h9 := powerful_iff.mp h.mid 3 Nat.prime_three h3
    obtain ⟨k,hk⟩ := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h.four h9
    rw [show (n:K)/36 = k by rw [hk]; push_cast; ring]
    exact natCast_mem J.integral k
  · have hu : ‖(3:K)‖ = 1 := by
      simpa using coprime_unit (Nat.prime_three.coprime_iff_not_dvd.mpr h3) hn
    obtain ⟨k,hk⟩ := h.four
    rw [show (n:K)/36 = k/9 by rw [hk]; push_cast; ring]
    have hg9 : J.Good 9 := by simpa using (show J.Good (↑(9:ℕ)) from natCast_mem J.integral 9)
    exact good_div_unit (natCast_mem J.integral k) hg9
      (by rw [show (9:K) = 3^2 by norm_num,norm_pow,hu,one_pow])

/-- The target and normalized displacement are chosen before the jet.
All jets integral on the quadratic base see an integral displacement. -/
theorem active_shift (h : Triple n) (hn : ‖(n:K)‖ < 1) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hI : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ∃ t w : K, t^12 = 1 ∧ ‖w‖ ≤ 1 ∧ t+((n:K)/6)*w = z ∧
      ∀ J : Jet K L, J.Good r → J.Good t ∧ J.Good w ∧ J.Good z := by
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  obtain ⟨t,w,ht,_,hw,heq,hroot,hd⟩ := active_polynomial h hn hζ hI he
  refine ⟨t,w,ht,hw,by rwa [show (n:K)/6 = 6*((n:K)/36) by ring],?_⟩
  intro J hg
  have hgζ := good_zeta hr hg hz
  have hgt := good_target hgζ hζ ht
  have hi : J.Good I := good_target hgζ hζ
    (by rw [show 12=2*6 by rfl,pow_mul,hI]; norm_num)
  have hh := good_h J h hn
  have hgw := good_scaled hgt hh hi hw hroot hd
  have hg6 : J.Good 6 := by simpa using (show J.Good (↑(6:ℕ)) from natCast_mem J.integral 6)
  exact ⟨hgt,hgw,heq ▸ hgt.add ((hg6.mul hh).mul hgw)⟩

end Erdos364.Jet
