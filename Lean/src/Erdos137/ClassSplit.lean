import Erdos137.Weak
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos137

/-- In the absence of a large prime cube, every odd exponent is at 2 or 3. -/
theorem classSplit (A x : ℕ) (h : Weak (A*x^2+1)) :
    (∃ d y : ℕ, d ∣ 6 ∧ 0 < y ∧ d*y^2 = A*x^2+1) ∨
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p^3 ∣ A*x^2+1 := by
  by_cases hc : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p^3 ∣ A*x^2+1
  · exact Or.inr hc
  left
  let n := A*x^2+1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let S := n.primeFactors.filter (fun p => n.factorization p % 2 = 1)
  have hs : S ⊆ ({2,3} : Finset ℕ) := by
    intro p hm
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hl := hp.two_le
    have hu : p < 5 := by
      by_contra! hp5
      have he := (hp.pow_dvd_iff_le_factorization hn).mp (h p hp hp5 hd)
      exact hc ⟨p,hp,hp5,(hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
    interval_cases p <;> simp
    exact (show ¬ Nat.Prime 4 by decide) hp |>.elim
  refine ⟨∏ p ∈ S, p, ∏ p ∈ n.primeFactors, p^(n.factorization p / 2), ?_, ?_, ?_⟩
  · rw [← (show (∏ p ∈ ({2,3} : Finset ℕ), p) = 6 by decide)]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs
  · exact Finset.prod_pos fun p hm => pow_pos (Nat.mem_primeFactors.mp hm).1.pos _
  · unfold S
    rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self hn)
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul]
    split
    · rw [Nat.mul_comm, ← pow_succ]
      exact congrArg (fun k : ℕ => p^k)
        (show n.factorization p / 2 * 2 + 1 = n.factorization p by omega)
    · rw [one_mul]
      exact congrArg (fun k : ℕ => p^k)
        (show n.factorization p / 2 * 2 = n.factorization p by omega)

theorem classUnits (A x p : ℕ) (hp : p.Prime) (hx : p^3 ∣ A*x^2+1) :
    ¬p ∣ A ∧ ¬p ∣ x := by
  have h : p ∣ A*x^2+1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hx
  have hh : ¬p ∣ A*x^2 := by
    intro ht
    have h1 := Nat.dvd_sub h ht
    rw [Nat.add_sub_cancel_left] at h1
    exact hp.not_dvd_one h1
  exact ⟨fun hd => hh (dvd_mul_of_dvd_left hd _),
    fun hd => hh (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self x (by decide : 2 ≠ 0))) _)⟩

private theorem classRootsOrdered (A u v p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : p^3 ∣ A*u^2+1) (hv : p^3 ∣ A*v^2+1) (huv : u ≤ v) :
    u ≡ v [MOD p^3] ∨ u+v ≡ 0 [MOD p^3] := by
  obtain ⟨hA,hpU⟩ := classUnits A u p hp hu
  have hd : p^3 ∣ (v+u)*(v-u) := by
    have he : A*u^2 ≡ A*v^2 [MOD p^3] :=
      Nat.ModEq.add_right_cancel' 1 (hu.modEq_zero_nat.trans hv.zero_modEq_nat)
    have hsub := he.dvd'
    rw [← Nat.mul_sub] at hsub
    rw [← Nat.sq_sub_sq]
    exact ((hp.coprime_iff_not_dvd.mpr hA).pow_left 3).dvd_of_dvd_mul_left hsub
  by_cases hsum : p ∣ v+u
  · have hdiff : ¬p ∣ v-u := by
      intro hs
      have h2 := Nat.dvd_sub hsum hs
      rw [show v+u-(v-u) = 2*u by omega] at h2
      have ht := (hp.dvd_mul.mp h2).resolve_right hpU
      have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    right
    rw [Nat.add_comm, Nat.modEq_zero_iff_dvd]
    exact ((hp.coprime_iff_not_dvd.mpr hdiff).pow_left 3).dvd_of_dvd_mul_right hd
  · left
    exact (Nat.modEq_iff_dvd' huv).mpr
      (((hp.coprime_iff_not_dvd.mpr hsum).pow_left 3).dvd_of_dvd_mul_left hd)

/-- A single certified root covers both progressions modulo the prime cube. -/
theorem classRoots (A x r p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : p^3 ∣ A*x^2+1) (hr : p^3 ∣ A*r^2+1) :
    x ≡ r [MOD p^3] ∨ x+r ≡ 0 [MOD p^3] := by
  rcases le_total x r with h | h
  · exact classRootsOrdered A x r p hp hp5 hx hr h
  rcases classRootsOrdered A r x p hp hp5 hr hx h with he | he
  · exact Or.inl he.symm
  · exact Or.inr (by rwa [Nat.add_comm])

/-- The Euler test for a root at a prime cube needs only one modular power. -/
theorem classEuler (A x p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : p^3 ∣ A*x^2+1) : (p-A%p)^((p-1)/2)%p = 1 := by
  have hd : p ∣ A*x^2+1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hx
  have ha : A+(p-A%p) ≡ 0 [MOD p] := by
    refine ((Nat.mod_modEq A p).symm.add_right _).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt A hp.pos).le]
    exact (dvd_refl p).modEq_zero_nat
  have hb := ha.mul_right (x^2)
  rw [add_mul, zero_mul] at hb
  have hu : (p-A%p)*x^2 ≡ 1 [MOD p] :=
    Nat.ModEq.add_left_cancel' _ (hb.trans hd.zero_modEq_nat)
  have ht := hu.pow ((p-1)/2)
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  rw [mul_pow, one_pow, ← pow_mul, show 2*((p-1)/2) = p-1 by omega] at ht
  have hxp := (hp.coprime_iff_not_dvd.mpr (classUnits A x p hp hx).2).symm
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hp hxp
  have hfinal := (hF.symm.mul_left ((p-A%p)^((p-1)/2))).trans ht
  rw [mul_one, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hfinal
  exact hfinal

theorem classNoRoot (A p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : (p-A%p)^((p-1)/2)%p ≠ 1) : ∀ x : ℕ, ¬ p^3 ∣ A*x^2+1 :=
  fun x hx => he (classEuler A x p hp hp5 hx)

/-- An explicitly bounded root supplies the two starting residues. -/
theorem classResidues (A x r p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : p^3 ∣ A*x^2+1) (hr : p^3 ∣ A*r^2+1) (hr' : r < p^3) :
    x % (p^3) = r ∨ x % (p^3) = p^3-r := by
  rcases classRoots A x r p hp hp5 hx hr with h | h
  · left
    exact Eq.trans h (Nat.mod_eq_of_lt hr')
  · right
    have hpos : 0 < r := Nat.pos_of_ne_zero (fun hz =>
      (classUnits A r p hp hr).2 (by rw [hz]; exact dvd_zero p))
    have hmod : r+(p^3-r) ≡ 0 [MOD p^3] := by
      rw [Nat.add_sub_of_le hr'.le]
      exact (dvd_refl _).modEq_zero_nat
    rw [Nat.add_comm] at hmod
    have he := Nat.ModEq.add_right_cancel' r (h.trans hmod.symm)
    exact Eq.trans he (Nat.mod_eq_of_lt (by omega : p^3-r < p^3))

end Erdos137
