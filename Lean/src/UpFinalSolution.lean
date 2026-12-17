import UpFinalPlanSheet
import UpFinalSheetPartMake

/-!
# Erdős problem 137

The answer to the existence question is negative. The witness formulation
below gives a prime of multiplicity exactly one in every such block.
-/

set_option autoImplicit false
namespace Erdos137

theorem erdos_137 :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Finset.Ioc n (n + k), x) :=
  FinalClose.negative_of_gridBridge
    (FinalPlanSheet.grid_of_assembly FinalPlanSheet.make_sheets)

theorem erdos_137_prime (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (∏ i ∈ Finset.range k, (a + i)) ∧
      ¬ p ^ 2 ∣ (∏ i ∈ Finset.range k, (a + i)) :=
  FinalClose.StatementCheck_consecutive_positive.mp erdos_137 a k ha hk

theorem erdos_137_formal_conjectures :
    ¬ FinalClose.formalConjectures_erdos_137_question :=
  FinalClose.StatementCheck.mp erdos_137

end Erdos137
#check Erdos137.erdos_137
#check Erdos137.erdos_137_prime
#print axioms Erdos137.erdos_137
#print axioms Erdos137.erdos_137_prime
#print axioms Erdos137.erdos_137_formal_conjectures
