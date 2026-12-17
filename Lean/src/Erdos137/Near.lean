import Erdos137.Basic
import Erdos137.Unique
import Mathlib.NumberTheory.Bertrand

namespace Erdos137

theorem simpleAt {a k i p : ℕ} (hp : Nat.Prime p) (hi : i < k) (hk : k ≤ p)
    (hd : p ∣ a + i) (hs : ¬ p ^ 2 ∣ a + i) : HasSimple (block a k) :=
  ⟨p, hp, simpleOfUnique a k i p hp hi hd hs (uniqueOfLarge a k i p hi hk hd)⟩

/-- Bertrand's prime in the top half is a term of the block. -/
theorem near (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) (h : a + k - 1 ≤ 2*k) :
    HasSimple (block a k) := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ((a+k-1)/2) (by omega)
  have he : a + (p-a) = p := by omega
  have hi : p - a < k := by omega
  have hd : p ∣ a + (p-a) := by rw [he]
  have hs : ¬ p^2 ∣ a + (p-a) := by
    rw [he]
    intro hsq
    have hle := Nat.le_of_dvd hp.pos hsq
    have := hp.one_lt
    nlinarith
  refine ⟨p,hp,simpleOfUnique a k (p-a) p hp hi hd hs ?_⟩
  intro l hlt hh
  obtain ⟨c,hc⟩ := hh
  have hc1 : c = 1 := by
    by_contra hn
    rcases Nat.eq_zero_or_pos c with hz | hz
    · rw [hz, mul_zero] at hc
      omega
    have hc2 : 2 ≤ c := by omega
    have := Nat.mul_le_mul_left p hc2
    omega
  rw [hc1,mul_one] at hc
  omega

/-- The large-prime step used after Sylvester–Schur. -/
theorem simple_below_square (a k : ℕ) (ha : 1 ≤ a) (h : a + k - 1 ≤ k^2)
    (ex : ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ block a k) : HasSimple (block a k) := by
  obtain ⟨p,hp,hk,hd⟩ := ex
  unfold block at hd
  obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rw [Finset.mem_range] at hi
  apply simpleAt hp hi hk.le hd
  intro hs
  have := Nat.le_of_dvd (show 0 < a + i by omega) hs
  have hlt : k^2 < p^2 := by nlinarith
  omega

end Erdos137
