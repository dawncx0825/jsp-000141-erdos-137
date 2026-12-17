import Erdos137.Short
import Erdos137.PowerParam

namespace Erdos137

def Weak (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → p^2 ∣ n

/-- Extract precisely the primes of exponent one (necessarily among 2 and 3).
For the other odd exponents put one copy of the prime into the cube base. -/
theorem weakParam (n : ℕ) (hn : 0 < n) (h : Weak n) :
    ∃ d b c : ℕ, d ∣ 6 ∧ 0 < b ∧ 0 < c ∧ n = d*b^2*c^3 := by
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
  have hd : d ∣ 6 := by
    have e : (∏ p ∈ ({2,3} : Finset ℕ), p) = 6 := by decide
    rw [← e]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hT
  refine ⟨d,b,c,hd,Finset.prod_pos (fun p hm => pow_pos (hp p hm).pos _),
    Finset.prod_pos (fun p hm => (hp p (Finset.mem_filter.mp hm).1).pos), ?_⟩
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

theorem squareNeighbours (a x : ℕ) (ha : 1 ≤ a) (h : Restricted a) (he : a+1 = x^2) :
    Weak (x-1) ∧ Weak (x+1) ∧ Weak (x^2+1) := by
  have hx : 1 ≤ x := by
    by_contra! hlt
    have : x = 0 := by omega
    have hx2 : 2 ≤ x^2 := he ▸ Nat.succ_le_succ ha
    simp [this] at hx2
  have hf : a = (x-1)*(x+1) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 1+z-1 = z by omega]
    nlinarith
  have hw : Weak ((x-1)*(x+1)) := by
    rw [← hf]
    exact h 0 (by decide)
  have hsep (p : ℕ) (hp : 5 ≤ p) (h₁ : p ∣ x-1) (h₂ : p ∣ x+1) : False := by
    have hd := Nat.dvd_sub h₂ h₁
    rw [show x+1-(x-1) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp5 hd
    have hc := hp.coprime_iff_not_dvd.mpr (hsep p hp5 hd)
    exact (hc.pow_left 2).dvd_of_dvd_mul_right (hw p hp hp5 (dvd_mul_of_dvd_left hd _))
  · intro p hp hp5 hd
    have hc := hp.coprime_iff_not_dvd.mpr (fun hh => hsep p hp5 hh hd)
    exact (hc.pow_left 2).dvd_of_dvd_mul_left (hw p hp hp5 (dvd_mul_of_dvd_right hd _))
  · rw [← he]
    exact h 2 (by decide)

end Erdos137
