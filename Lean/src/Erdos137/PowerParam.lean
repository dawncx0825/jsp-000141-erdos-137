import Erdos137.Basic
import Mathlib.Data.Nat.Squarefree

namespace Erdos137

/-- Put exactly the primes of odd multiplicity into the cube factor. -/
theorem powerParamSquarefree (y : ℕ) (hy : 1 ≤ y) (h : Powerful y) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ Squarefree c ∧ y = b^2*c^3 := by
  have hy0 : y ≠ 0 := by omega
  let f (p : ℕ) := y.factorization p / 2 - y.factorization p % 2
  let S := y.primeFactors.filter (fun p => y.factorization p % 2 = 1)
  let b := ∏ p ∈ y.primeFactors, p ^ f p
  let c := ∏ p ∈ S, p
  have hp (p : ℕ) (hm : p ∈ y.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hm).1
  have hs (p : ℕ) (hm : p ∈ S) : p.Prime :=
    hp p (Finset.mem_filter.mp hm).1
  refine ⟨b, c, Finset.prod_pos (fun p hm => pow_pos (hp p hm).pos _),
    Finset.prod_pos (fun p hm => (hs p hm).pos), ?_, ?_⟩
  · unfold c
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p h₁ q h₂ hne => ?_)
      (fun p hm => (hs p hm).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p h₁) (hs q h₂)).mpr hne)
  · unfold b c S
    rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_factorization_pow_eq_self hy0).symm.trans ?_
    apply Finset.prod_congr rfl
    intro p hm
    have he : 2 ≤ y.factorization p :=
      ((hp p hm).pow_dvd_iff_le_factorization hy0).mp (h p hm)
    rw [← pow_mul]
    unfold f
    split
    · rw [← pow_add]
      exact congrArg (fun n : ℕ => p ^ n) (by omega)
    · rw [one_pow, mul_one]
      exact congrArg (fun n : ℕ => p ^ n) (by omega)

theorem powerParam (y : ℕ) (hy : 1 ≤ y) (h : Powerful y) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ y = b^2*c^3 := by
  obtain ⟨b,c,hb,hc,_,he⟩ := powerParamSquarefree y hy h
  exact ⟨b,c,hb,hc,he⟩

theorem powerParamCoprime {y b c : ℕ} (hc : y.Coprime 30) (he : y = b^2*c^3) :
    b.Coprime 30 ∧ c.Coprime 30 := by
  rw [he] at hc
  exact ⟨Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self b (by decide)) _) hc,
    Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self c (by decide)) _) hc⟩

end Erdos137
