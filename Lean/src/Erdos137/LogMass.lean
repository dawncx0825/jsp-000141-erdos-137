import Erdos137.Active
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Real

namespace Erdos137
noncomputable section

def primeMass (a : ℕ) (j : ℕ → ℕ) (p : ℕ) : ℝ := activeExp a j p * log p

theorem primeMass_nonneg (a : ℕ) (j : ℕ → ℕ) (p : ℕ) (hp : p.Prime) :
    0 ≤ primeMass a j p :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem logProduct (a : ℕ) (j : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    log ((∏ p ∈ s, p ^ activeExp a j p : ℕ) : ℝ) = ∑ p ∈ s, primeMass a j p := by
  rw [Nat.cast_prod, log_prod (by
    intro p hp
    exact_mod_cast (pow_ne_zero _ (hs p hp).ne_zero : p ^ activeExp a j p ≠ 0))]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_pow, log_pow]
  rfl

theorem logActive (a m : ℕ) (ha : 1 ≤ a) (powful : Powerful (block a (m+1)))
    (j : ℕ → ℕ) (hmax : ∀ p, j p ≤ m ∧
      ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p) :
    log (block a (m+1)) - log m.factorial - log (primorial m) ≤
      ∑ p ∈ (block a (m+1)).primeFactors, primeMass a j p := by
  have hn := Nat.pos_of_ne_zero (block_ne a (m+1) ha)
  have hf := Nat.factorial_pos m
  have hpr := primorial_pos m
  have hact := active_pos a m j
  have h := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hf hpr) hact)
    (activeMass a m ha powful j hmax)
  have hl := log_le_log (show (0:ℝ) < block a (m+1) by exact_mod_cast hn)
    (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hl
  unfold activeProduct at hl
  rw [logProduct a j _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1)] at hl
  linarith

theorem logFiber (a m i : ℕ) (ha : 1 ≤ a) (hi : i ≤ m) (j : ℕ → ℕ) :
    (∑ p ∈ (block a (m+1)).primeFactors with j p = i, primeMass a j p) ≤
      log (a+m : ℕ) := by
  let s := (block a (m+1)).primeFactors.filter fun p => j p = i
  have hs : ∀ p ∈ s, p.Prime := fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  rw [← logProduct a j s hs]
  have ht : 0 < ∏ p ∈ s, p ^ activeExp a j p := prod_pos fun p hp => pow_pos (hs p hp).pos _
  exact log_le_log (by exact_mod_cast ht) (Nat.cast_le.mpr
    ((Nat.le_of_dvd (by omega : 0 < a+i) (fiberDvd a m i ha j)).trans (by omega)))

end
end Erdos137
