import Erdos137.GlobalLoss
import Erdos137.SmallVal

namespace Erdos137.Beal
open Finset

def residueCost (m p J : ℕ) (v : ℕ → ℕ) : ℕ :=
  tally (fun i => if i % p = J % p then v i else 0) (m+1)

/-- Transfer the two integer tests at every peak to real loss allowances
in units of a millionth. -/
theorem smallValid (m : ℕ) (v D : ℕ → ℕ) (hm : m ≤ 33)
    (hv : ∀ p : ℕ, p.Prime → p ≤ m → ∀ J ≤ m,
      activeCost m p J v ≤ D p ∧ (m+1 < p^2 → residueCost m p J v ≤ D p)) :
    ValidLoss m (fun i => (v i : ℝ) / 1000000) (fun p => (D p : ℝ) / 1000000) := by
  intro p hp hpm
  refine ⟨by positivity, ?_⟩
  intro J hJ
  obtain ⟨hact, hres⟩ := hv p hp hpm J hJ
  constructor
  · have h := (activeBound m p J v hm hp hJ).trans hact
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h
  · intro hshort
    have h := hres hshort
    rw [residueCost, tally_eq, ← sum_filter] at h
    rw [← sum_filter, ← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h

end Erdos137.Beal
