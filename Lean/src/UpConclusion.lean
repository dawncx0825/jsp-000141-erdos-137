import Application
import UpRoute

namespace Erdos137
open Finset

/-- This implication exposes the unresolved local and global tests in TrialRoute. -/
theorem negative_of_trials (h : Up.TrialRoute) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) :=
  Beal.ofHeight (Up.height_of_trials h)

theorem witness_of_trials (h : Up.TrialRoute) (n k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (∏ x ∈ Ioc n (n+k), x) ∧ ¬ p^2 ∣ (∏ x ∈ Ioc n (n+k), x) :=
  (simple_iff _).mpr fun hc => negative_of_trials h ⟨k,hk,n,hc⟩

end Erdos137
#print axioms Erdos137.negative_of_trials
#print axioms Erdos137.witness_of_trials
