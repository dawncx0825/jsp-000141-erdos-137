import JSP300.Basic
import JSP300.Rescale
import JSP300.LocalFlag

namespace Erdos364.Directions
open IsUltrametricDist Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

private theorem norm_dvd {d : ℕ} (h : d ∣ n) : ‖(n:K)‖ ≤ ‖(d:K)‖ := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K k)

theorem coprime_unit {p : ℕ} (hc : p.Coprime n) (hn : ‖(n:K)‖ < 1) : ‖(p:K)‖ = 1 := by
  have he := Nat.gcd_eq_gcd_ab p n
  rw [hc.gcd_eq_one] at he
  have he' := congrArg (fun z : ℤ => (z:K)) he
  push_cast at he'
  have h1 : 1 ≤ max ‖(p:K)‖ ‖(n:K)‖ := by
    have h := norm_add_le_max ((p:K)*(Nat.gcdA p n)) ((n:K)*(Nat.gcdB p n))
    rw [← he',norm_one,norm_mul,norm_mul] at h
    exact h.trans (max_le_max
      (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _))
      (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)))
  exact le_antisymm (norm_natCast_le_one K p) ((le_max_iff.mp h1).resolve_right hn.not_ge)

theorem active_bound [CharZero K] (h : Triple n) (hn : ‖(n:K)‖ < 1) :
    ‖(n:K)‖ ≤ ‖(36:K)‖ ∧ ‖(n:K)‖ < ‖(6:K)‖ := by
  have hh : ‖(n:K)‖ ≤ ‖(36:K)‖ := by
    by_cases h3 : 3 ∣ n
    · have h9 := powerful_iff.mp h.mid 3 Nat.prime_three h3
      have h36 : 36 ∣ n := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h.four h9
      simpa using (norm_dvd (K:=K) h36)
    · have hu : ‖(3:K)‖ = 1 := by
        simpa using coprime_unit (Nat.prime_three.coprime_iff_not_dvd.mpr h3) hn
      rw [show (36:K) = 4*3^2 by norm_num,norm_mul,norm_pow,hu,one_pow,mul_one]
      simpa using (norm_dvd (K:=K) h.four)
  refine ⟨hh,?_⟩
  rw [show (36:K) = 6^2 by norm_num,norm_pow] at hh
  have hpos : (0:ℝ) < ‖(n:K)‖ := by
    by_contra! hz
    have h0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    have hn0 : (n:K) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := h.big; omega)
    contradiction
  nlinarith [norm_nonneg (6:K)]

variable [CharZero K] {z ζ I : K}

theorem active_polynomial (h : Triple n) (hn : ‖(n:K)‖ < 1)
    (hζ : IsPrimitiveRoot ζ 12) (hI : I^2 = -1)
    (he : z^12-1 = 2*I*n*z^6) :
    ∃ t w : K, t^12 = 1 ∧ ‖(n:K)/36‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      t+6*((n:K)/36)*w = z ∧
      eval w (scaled t ((n:K)/36) I) = 0 ∧
      ‖eval w (derivative (scaled t ((n:K)/36) I))‖ = 1 := by
  have hn0 : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.big; omega)
  have hn36 : (n:K)/36 ≠ 0 := div_ne_zero hn0 (by norm_num)
  have hi : ‖I‖ = 1 := unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)
  have hu : ‖2*I*(n:K)‖ ≤ 1 := by
    rw [norm_mul,norm_mul,hi,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hn.le).trans
      (by simpa using norm_natCast_le_one K 2)
  have hz := cover_unit hu he
  obtain ⟨t,ht,hd⟩ := active_distance hζ hI hz he
  let w := (z-t)/(6*((n:K)/36))
  have hw : t+6*((n:K)/36)*w = z := by
    unfold w
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn36)]
    ring
  refine ⟨t,w,ht,?_,?_,hw,?_,?_⟩
  · rw [norm_div,div_le_one (norm_pos_iff.mpr (by norm_num))]
    exact (active_bound h hn).1
  · unfold w
    rw [norm_div,div_le_one (norm_pos_iff.mpr (mul_ne_zero (by norm_num) hn36)),
      show 6*((n:K)/36) = n/6 by ring,norm_div,le_div_iff₀ (norm_pos_iff.mpr (by norm_num))]
    exact hd
  · exact scaled_root ht hn36 (by rw [he]; ring) hw
  · rw [scaled_derivative hn36 hw,norm_mul,norm_pow,hz,one_pow,one_mul,
      show 36*((n:K)/36) = n by ring,sub_eq_add_neg]
    have hlt : ‖-(I*(n:K))‖ < ‖z^6‖ := by
      rw [norm_neg,norm_mul,hi,one_mul,norm_pow,hz,one_pow]
      exact hn
    rw [norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le,norm_pow,hz,one_pow]

end Erdos364.Directions
