import UpChebRealOrdering

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section

def periodTarget {k : ℕ} (G : ℕ) (i : Option (Fin k)) : ℝ :=
  match i with
  | none => (G:ℝ)^6
  | some s => (s.val+1:ℝ)*(log G)^8

theorem periodTarget_bounds (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ i : Option (Fin k),
      (log G)^4 ≤ periodTarget G i ∧ periodTarget G i + 1 ≤ timing G := by
  filter_upwards [go.eventually (eventually_ge_atTop 10),
    eventually_ge_atTop k,eventually_ge_atTop (2:ℕ)] with G hl hk hG i
  change 10 ≤ log G at hl
  have hg : 2 ≤ (G:ℝ) := by exact_mod_cast hG
  have hg' : 0 < (G:ℝ) := by linarith
  have hg₁ : 1 ≤ (G:ℝ) := by linarith
  have hl₁ : 1 ≤ log G := by linarith
  have hlg := log_le_self hg'.le
  have ht : (G:ℝ)^9+1 ≤ timing G := by
    have hten : (G:ℝ)^10 ≤ timing G := by
      rw [timing,← exp_log (pow_pos hg' 10),log_pow,exp_le_exp]
      push_cast
      nlinarith
    refine le_trans ?_ hten
    rw [show (G:ℝ)^10 = (G:ℝ)^9*G by ring]
    nlinarith [one_le_pow₀ (n:=9) hg₁]
  cases i with
  | none =>
    simp only [periodTarget]
    exact ⟨(pow_le_pow_left₀ (by linarith) hlg 4).trans (pow_le_pow_right₀ hg₁ (by decide)),
      (add_le_add (pow_le_pow_right₀ hg₁ (show 6 ≤ 9 by decide)) le_rfl).trans ht⟩
  | some s =>
    simp only [periodTarget]
    have hi : (s.val:ℝ)+1 ≤ G := by exact_mod_cast s.isLt.trans_le hk
    constructor
    · exact (pow_le_pow_right₀ hl₁ (show 4 ≤ 8 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by simp))
    · refine le_trans ?_ ht
      rw [show (G:ℝ)^9 = G*(G:ℝ)^8 by ring]
      gcongr

theorem periods (K : Type) [Field K] [NumberField K] (k : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ᶠ G : ℕ in atTop, ∀ p₀ : Nat.Primes,
      ∃ p : Option (Fin k) → Nat.Primes,
        (∀ i, p i ≠ p₀ ∧ Eligible K C (p i) ∧
          periodTarget G i < log (p i).val ∧ log (p i).val < periodTarget G i + 1) ∧
        CanPlace univ p ((eps G)^2) (exp ((b:ℝ)*(log G)^2)) := by
  obtain ⟨C,b,hC,h⟩ := simultaneous K (Option (Fin k)) 2
  refine ⟨C,b,hC,?_⟩
  filter_upwards [h,periodTarget_bounds k] with G hG ht p₀
  exact hG p₀ _ (fun i => (ht i).1) (fun i => (ht i).2)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.periods
