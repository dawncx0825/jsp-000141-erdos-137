import Erdos137.Stability
import Erdos137.LogMass

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Erdos137.Beal
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- The assignment uses increasing term indices. The flags measure
distances from X = a + m, hence have index m − j(p). -/
def blockFlag (a m : ℕ) (j : ℕ → ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (v : FinPlace K) : Flag :=
  let p := v.resPrime.val
  let c := primeMass a j p
  have hc := primeMass_nonneg a j p v.resPrime.property
  atIndex ((m : ℤ) - j p) (u (j p)*c) c (mul_nonneg (hu _) hc) hc

theorem mass_off (a m p : ℕ) (ha : 1 ≤ a) (j : ℕ → ℕ) (hj : j p ≤ m)
    (hp : p.Prime) (hn : p ∉ (block a (m+1)).primeFactors) :
    primeMass a j p = 0 := by
  have he : (a+j p).factorization p = 0 := by
    by_contra he
    have hd : a+j p ∣ block a (m+1) :=
      Finset.dvd_prod_of_mem (fun i => a+i) (Finset.mem_range.mpr (by omega))
    exact hn (hp.mem_primeFactors ((Nat.dvd_of_factorization_pos he).trans hd) (block_ne _ _ ha))
  simp [primeMass, activeExp, he]

theorem blockFlagFits (a m : ℕ) (ha : 1 ≤ a) (j : ℕ → ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (n : ℤ) (hn : (n : K) ≠ 0) (v : FinPlace K) :
    (blockFlag a m j u hu v).Fits v (point (K := K) (a+m) n) := by
  let p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have he : (m : ℤ) - j p - (a+m) = -((a+j p : ℕ) : ℤ) := by omega
  have hv : padicValInt p ((m : ℤ) - j p - (a+m)) = (a+j p).factorization p := by
    rw [he, Nat.factorization_def _ hp]
    simp only [padicValInt, Int.natAbs_neg, Int.natAbs_natCast]
  by_cases ht : 2 ≤ (a+j p).factorization p
  · apply fits v _ _ _ hn (by change (m : ℤ) - j p - (a+m) ≠ 0; omega) (hv.symm ▸ ht)
    change primeMass a j p / Real.log p = (padicValInt p ((m : ℤ) - j p - (a+m)) : ℝ)
    rw [hv]
    have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp [primeMass, activeExp, ht, hl]
  · have hz : primeMass a j v.resPrime.val = 0 := by
      change primeMass a j p = 0
      simp [primeMass, activeExp, ht]
    unfold blockFlag
    dsimp only
    simp only [hz, mul_zero]
    exact fitsZero v _ _ n hn

end
end Erdos137.Beal
