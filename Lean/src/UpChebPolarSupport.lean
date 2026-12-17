import UpChebPolarScale
import ScalarFrameCarrySupport

namespace Erdos137.Calibration
open Finset Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] (T : Finset (FinPlace K))

theorem prefix_factors (L : ℕ) :
    ∀ r ∈ (support T ^ L).primeFactors, r ≤ support T := by
  intro r hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  exact Nat.le_of_dvd (support_pos T) (hp.dvd_of_dvd_pow hd)

/-- The cutoff is chosen from the fixed support. The exponent of the
prefix is quantified after the period and all the auxiliary primes. -/
theorem sweep_primes (n : ℕ) :
    ∀ᶠ G : ℝ in atTop, ∀ v : FinPlace K, G^6 < log v.resPrime.val →
      (2*exp (3*(2*G)^3))^(3^n*Module.finrank ℚ K) < (v.resPrime.val:ℝ) ∧
      ∀ (I : Type) (ρ : I → FinPlace K),
        (∀ i, support T < (ρ i).resPrime.val ∧
          ((ρ i).resPrime.val:ℝ) ≤ exp (2*(2*G)^3)) →
        ∀ L : ℕ, 0 < support T ^ L ∧ (support T ^ L).Coprime v.resPrime.val ∧
          (∀ i, v.resPrime.val.Coprime (ρ i).resPrime.val) ∧
          (∀ i, (support T ^ L).Coprime (ρ i).resPrime.val) := by
  filter_upwards [polar_avoidance (3^n*Module.finrank ℚ K),
    (tendsto_pow_atTop (α:=ℝ) (by decide : 6 ≠ 0)).eventually
      (eventually_ge_atTop (support T:ℝ))] with G ha hg v hp
  change (support T:ℝ) ≤ G^6 at hg
  have hlarge : (support T:ℝ) < v.resPrime.val :=
    (hg.trans_lt hp).trans_le (log_le_self (Nat.cast_nonneg _))
  have hn : support T < v.resPrime.val := by exact_mod_cast hlarge
  obtain ⟨hb,hh⟩ := ha v.resPrime hp
  refine ⟨hb,?_⟩
  intro I ρ hρ L
  have hL := pow_pos (support_pos T) L
  have h (i : I) := hh (support T) _ hL (prefix_factors T L)
    (ρ i).resPrime (hρ i).1 (hρ i).2
  refine ⟨hL,?_,fun i => (h i).1,fun i => (h i).2⟩
  apply Nat.Coprime.symm
  refine v.resPrime.property.coprime_iff_not_dvd.mpr fun hd => ?_
  exact hn.not_ge (prefix_factors T L v.resPrime.val
    (v.resPrime.property.mem_primeFactors hd hL.ne'))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.prefix_factors
#print axioms Erdos137.Calibration.sweep_primes
