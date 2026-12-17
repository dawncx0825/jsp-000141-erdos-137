import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.RamificationInertia.Ramification

namespace Erdos137.Up
open NumberField
noncomputable section
variable (K : Type) [Field K] [NumberField K]

def good (M : ℕ) := ∀ Q : Ideal (𝓞 K), Q.IsPrime →
  Q.LiesOver (Ideal.span {(M:ℤ)}) → Q.ramificationIdx ℤ = 1

theorem good_large {M : ℕ} (hm : M.Prime) (h : (discr K).natAbs < M) : good K M := by
  have hp : Prime (M:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hm)
  have hnd : ¬ (M:ℤ) ∣ discr K := by
    intro hd
    have ht : M ∣ (discr K).natAbs := by
      obtain ⟨b,hb⟩ := hd
      rw [hb,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) ht)
  intro Q hQ ho
  have hu := (not_dvd_discr_iff_forall_mem K (𝓞 K) hp).mp hnd Q hQ
    ((Ideal.liesOver_span_iff hQ.ne_top hp).mp ho)
  exact Q.ramificationIdx_eq_one ℤ

theorem prime_above (N : ℕ) : ∃ M : ℕ, M.Prime ∧ N < M ∧ M%2=1 ∧ good K M := by
  obtain ⟨M,hM,hm⟩ := Nat.exists_infinite_primes (max (max N 2) (discr K).natAbs + 1)
  exact ⟨M,hm,by omega,(hm.eq_two_or_odd.resolve_left (by omega)),good_large K hm (by omega)⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.good_large
#print axioms Erdos137.Up.prime_above
