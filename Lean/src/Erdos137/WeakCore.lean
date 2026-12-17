import Erdos137.Weak

namespace Erdos137

/-- The simple prime factors of a weak number lie in {2,3}. -/
def linearPart (n : ℕ) : ℕ :=
  (if n.factorization 2 = 1 then 2 else 1) * (if n.factorization 3 = 1 then 3 else 1)

theorem weakSquarefree (n : ℕ) (hn : 0 < n) (h : Weak n) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ Squarefree c ∧ n = linearPart n*b^2*c^3 := by
  let T := n.primeFactors.filter (fun p => n.factorization p = 1)
  let S := n.primeFactors.filter (fun p => n.factorization p ≠ 1 ∧ n.factorization p % 2 = 1)
  let f (p : ℕ) := n.factorization p / 2 - n.factorization p % 2
  let d := ∏ p ∈ T, p
  let b := ∏ p ∈ n.primeFactors, p ^ f p
  let c := ∏ p ∈ S, p
  have hp (p : ℕ) (hm : p ∈ n.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hm).1
  have hT : T ⊆ ({2,3} : Finset ℕ) := by
    intro p hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    have hpr := hp p hm
    have hl := hpr.two_le
    have hu : p < 5 := by
      by_contra! hu
      have hd := (Nat.mem_primeFactors.mp hm).2.1
      have := (hpr.pow_dvd_iff_le_factorization hn.ne').mp (h p hpr hu hd)
      omega
    interval_cases p <;> simp
    exact (show ¬ Nat.Prime 4 by decide) hpr |>.elim
  have hTe : T = ({2,3} : Finset ℕ).filter (fun p => n.factorization p = 1) := by
    ext p
    constructor
    · intro hm
      exact Finset.mem_filter.mpr ⟨hT hm,(Finset.mem_filter.mp hm).2⟩
    · intro hm
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
      have hpr : p.Prime := by
        simp at hm
        rcases hm with rfl|rfl <;> decide
      exact Finset.mem_filter.mpr ⟨hpr.mem_primeFactors
        ((hpr.dvd_iff_one_le_factorization hn.ne').mpr he.ge) hn.ne',he⟩
  have hd : linearPart n = d := by
    unfold linearPart d
    rw [hTe, Finset.prod_filter]
    simp
  have hs (p : ℕ) (hm : p ∈ S) : p.Prime := hp p (Finset.mem_filter.mp hm).1
  refine ⟨b,c,Finset.prod_pos (fun p hm => pow_pos (hp p hm).pos _),
    Finset.prod_pos (fun p hm => (hs p hm).pos), ?_, ?_⟩
  · unfold c
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p h₁ q h₂ hne => ?_)
      (fun p hm => (hs p hm).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p h₁) (hs q h₂)).mpr hne)
  rw [hd]
  unfold d b c T S
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans ?_
  apply Finset.prod_congr rfl
  intro p _
  by_cases he : n.factorization p = 1
  · simp [f, he]
  rw [ite_eq_right he, one_mul]
  simp only [ne_eq, he, not_false_eq_true, true_and, ← pow_mul]
  unfold f
  split
  · rw [← pow_add]
    exact congrArg (fun t : ℕ => p^t) (by omega)
  · rw [one_pow, mul_one]
    exact congrArg (fun t : ℕ => p^t) (by omega)


theorem weakCore (n : ℕ) (hn : 0 < n) (h : Weak n) :
    ∃ e t x : ℕ, e ∣ 6 ∧ 0 < t ∧ t.Coprime 6 ∧ 0 < x ∧
      n = linearPart n * (e*t)^3 * x^2 := by
  obtain ⟨x,c,hx,hc,hs,he⟩ := weakSquarefree n hn h
  let e := c.gcd 6
  let t := c / e
  have hf : e*t = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht : 0 < t := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hf; omega)
  have hco : t.Coprime 6 := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hp6
    have hpe : p ∣ e := Nat.dvd_gcd ((dvd_mul_of_dvd_right hpt e).trans (dvd_of_eq hf)) hp6
    have hpp : p*p ∣ c := hf ▸ (mul_dvd_mul hpe hpt)
    exact hp.ne_one (Nat.isUnit_iff.mp (hs p hpp))
  refine ⟨e,t,x,Nat.gcd_dvd_right _ _,ht,hco,hx,?_⟩
  rw [hf, mul_right_comm]
  exact he

end Erdos137
#print axioms Erdos137.weakCore
