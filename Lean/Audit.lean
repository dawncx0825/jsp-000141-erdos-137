import UpFinalSolution

/- Check the statement with the divisibility condition written out in full. -/
set_option autoImplicit false

theorem erdos137_explicit :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, ∀ p : ℕ, p.Prime →
      p ∣ (∏ x ∈ Finset.Ioc n (n+k), x) → p ^ 2 ∣ (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k, hk, n, h⟩
  obtain ⟨p, hp, hd, hnd⟩ :=
    Erdos137.FinalClose.StatementCheck_Ioc_witness.mp Erdos137.erdos_137 k hk n
  exact hnd (h p hp hd)

#print Erdos137.Powerful
#check Erdos137.erdos_137
#check Erdos137.erdos_137_prime
#check erdos137_explicit
#print axioms Erdos137.erdos_137
#print axioms Erdos137.erdos_137_prime
#print axioms Erdos137.erdos_137_formal_conjectures
#print axioms erdos137_explicit
