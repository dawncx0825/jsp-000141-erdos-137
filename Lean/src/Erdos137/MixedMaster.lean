import Erdos137.MixedHeight
import Erdos137.MixedLocal
import Erdos137.MixedSupport

open Real Finset
namespace Erdos137
namespace Mixed

noncomputable def totalWeight (n : ℕ) := ∑ p ∈ support n, weight p (n.factorization p)*log p
noncomputable def pivot (n p : ℕ) :=
  score p (n.factorization p) ((adj n).factorization p)*log p

private theorem log_nonneg_prime (p : ℕ) (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem totalWeight_lower (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) :
    11/50 * (log (a+1:ℕ) - log 2 - log 3) ≤ totalWeight (a+1) := by
  let n := a+1
  have hl := Beal.log_primes n (by unfold n; omega) (support n) (support_center n)
  have hs : (∑ p ∈ support n, 11/50 * ((n.factorization p:ℝ) -
      (if p = 2 then 1 else 0) - (if p = 3 then 1 else 0)) * log p) ≤ totalWeight n := by
    apply sum_le_sum
    intro p hp
    have hpr := prime_support n p hp
    exact mul_le_mul_of_nonneg_right
      (weight_lower p _ (fun h5 => (no_simple a p ha h hpr h5).1) hpr) (log_nonneg_prime p hpr)
  have h₂ := sum_cost n 2 (by simp [support]) (fun _ => 1)
  have h₃ := sum_cost n 3 (by simp [support]) (fun _ => 1)
  simp only [mul_assoc,sub_mul,sum_sub_distrib,← mul_sum] at hs
  rw [← hl,h₂,h₃,one_mul,one_mul] at hs
  exact hs

theorem stable (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) (hb : 2^44 ≤ a+1) :
    (pointHeight (a+1) + log 2/2)/4 < totalWeight (a+1)/2 := by
  exact (stability_numeric _ hb).trans_le
    (div_le_div_of_nonneg_right (totalWeight_lower a ha h) (by norm_num))

theorem pivot_lower (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) :
    Y * log (a+1:ℕ) + (Z-Y) * highMass (a+1) -
        localCost Y ((a+1).factorization 2) * log 2 -
        localCost Y ((a+1).factorization 3) * log 3 ≤
      100/79 * (∑ p ∈ support (a+1), pivot (a+1) p) := by
  let n := a+1
  have hn : 1 < n := by unfold n; omega
  have hl := Beal.log_primes n (by omega) (support n) (support_center n)
  have hs : (∑ p ∈ support n,
      (Y * (n.factorization p * log p) +
        (Z-Y) * ((if 5 ≤ p ∧ 3 ≤ n.factorization p then (n.factorization p:ℝ) else 0) * log p) -
        (if p = 2 then localCost Y (n.factorization p) else 0) * log p -
        (if p = 3 then localCost Y (n.factorization p) else 0) * log p))
      ≤ 100/79 * (∑ p ∈ support n, pivot n p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpr := prime_support n p hp
    have hp3 : p = 3 → n.factorization p = 0 → 1 ≤ (adj n).factorization p :=
      fun e => by subst p; exact three_adj n hn
    unfold pivot
    have hlocal := mul_le_mul_of_nonneg_right
      (score_lower p (n.factorization p) ((adj n).factorization p) hpr (no_simple a p ha h hpr) hp3)
      (log_nonneg_prime p hpr)
    linarith only [hlocal]
  have h₂ := sum_cost n 2 (by simp [support]) (localCost Y)
  have h₃ := sum_cost n 3 (by simp [support]) (localCost Y)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hs
  rw [← hl,← highMass_support n,h₂,h₃] at hs
  exact hs

end Mixed
open Mixed

/-- The remaining relative comparison after localization in reciprocal
frequency. The costs include the different, reflection and all contacts.
The stability hypothesis is sufficient by the wedge estimate for this
specific point and the uniform orbit of marked lines. -/
def MixedMaster : Prop :=
  ∀ n : ℕ, 1 < n →
    (pointHeight n + log 2/2)/4 < totalWeight n/2 →
    (∑ p ∈ Mixed.support n, pivot n p) ≤ (79/50)*pointHeight n + cost/2

theorem mixedInput_of_master (h : MixedMaster) : MixedInput := by
  intro a ha hr hb
  have h₁ := h (a+1) (by omega) (stable a ha hr hb)
  have h₂ := height_upper _ hb
  have h₃ := pivot_lower a ha hr
  unfold K
  linarith only [h₁,h₂,h₃]

theorem heightInput_of_master (h : MixedMaster) : HeightInput :=
  heightInput_of_mixed (mixedInput_of_master h)

end Erdos137

#print axioms Erdos137.mixedInput_of_master
#print axioms Erdos137.heightInput_of_master
