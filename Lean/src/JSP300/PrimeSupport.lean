import JSP300.PrimeMass

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Score
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {p q n : ℕ} {v : FinitePlace K}

theorem prime_unique (hp : p.Prime) (hq : q.Prime) (hvp : v ∈ above K p)
    (hvq : v ∈ above K q) : p = q := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  by_contra hne
  have h : ‖(q:K)‖ < 1 := at_prime hq hvq
  have h1 : v p = 1 := Directions.coprime_unit ((Nat.coprime_primes hp hq).mpr hne) h
  exact (at_prime hp hvp).ne h1

theorem above_active (h : Triple n) (hpn : p ∈ n.primeFactors)
    (hv : v ∈ above K p) : v ∈ active K n h.big := by
  obtain ⟨hp,⟨k,hk⟩,_⟩ := Nat.mem_primeFactors.mp hpn
  apply mem_places.mpr
  rw [hk,Nat.cast_mul,map_mul]
  exact ((mul_le_of_le_one_right (AbsoluteValue.nonneg _ _) (finite_nat v k)).trans_lt
    (at_prime hp hv)).ne

theorem active_above (h : Triple n) (hv : v ∈ active K n h.big) :
    ∃ p ∈ n.primeFactors, v ∈ above K p := by
  by_contra! hn
  apply mem_places.mp hv
  have hprod : ∏ p ∈ n.primeFactors, p^(n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self (by have := h.big; omega)
  calc
    v n = v ((↑(∏ p ∈ n.primeFactors, p^(n.factorization p))):K) := by rw [hprod]
    _ = 1 := by
      rw [Nat.cast_prod,map_prod]
      apply prod_eq_one
      intro p hp
      have hne := (Nat.mem_primeFactors.mp hp).1.ne_zero
      have hpp := hn p hp
      rw [above,dite_eq_right hne,mem_places,not_not] at hpp
      rw [Nat.cast_pow,map_pow,hpp,one_pow]

theorem support_cases (h : Triple n) (hs : p ∈ support n) :
    p.Prime ∧ (2 ≤ n.factorization p ∨ (p = 3 ∧ n.factorization p = 0)) := by
  by_cases hpn : p ∈ n.primeFactors
  · obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hpn
    exact ⟨hp,Or.inl ((hp.pow_dvd_iff_le_factorization hn).mp
      (powerful_iff.mp h.mid p hp hd))⟩
  · have he : p = 3 := (mem_insert.mp hs).resolve_right hpn
    exact ⟨he.symm ▸ Nat.prime_three,Or.inr ⟨he,Finsupp.notMem_support_iff.mp hpn⟩⟩

/-- A rational-prime contribution can be spread over all places above that
prime. The local degree is included in the finite absolute value. -/
theorem total_places (K : Type*) [Field K] [NumberField K] (h : Triple n) :
    total n = ∑ p ∈ support n, ∑ v ∈ above K p, localGain p (n.factorization p)*ell v p := by
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum,sum_ell K (support_cases h hp).1]

noncomputable def ratio (n : ℕ) (v : FinitePlace K) : ℝ :=
  ∑ p ∈ n.primeFactors, if v ∈ above K p then dp p (n.factorization p)/cp p (n.factorization p)
    else 0

theorem ratio_at (hpn : p ∈ n.primeFactors) (hv : v ∈ above K p) :
    ratio n v = dp p (n.factorization p)/cp p (n.factorization p) := by
  unfold ratio
  rw [sum_eq_single_of_mem p hpn,ite_eq_left hv]
  intro q hq hne
  exact ite_eq_right fun he => hne (prime_unique (Nat.mem_primeFactors.mp hq).1
    (Nat.mem_primeFactors.mp hpn).1 he hv)

theorem ratio_range (h : Triple n) (hv : v ∈ active K n h.big) :
    1/2 ≤ ratio n v ∧ ratio n v ≤ 1 := by
  obtain ⟨p,hp,hv⟩ := active_above h hv
  rw [ratio_at hp hv]
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact (active_ratios p _ ((hpr.pow_dvd_iff_le_factorization hn).mp
    (powerful_iff.mp h.mid _ hpr hd))).2

end
end Erdos364.Stability
