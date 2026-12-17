import Erdos137.MixedPlaces

namespace Erdos137
open Real Finset
namespace Mixed
noncomputable section

/-- At 3, a missing centre factor is charged the full loss one.
At large primes Restricted rules out both types of simple factor. -/
def weakJet (p m : ℕ) := jet p m (if p = 3 then 1 else 0)

def weakPivot (n p : ℕ) :=
  net (proximity p (n.factorization p)) (weakJet p (n.factorization p))
    (weight p (n.factorization p)) * log p

theorem weakPivot_lower (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) :
    Y * log (a+1:ℕ) + (Z-Y) * highMass (a+1) -
        localCost Y ((a+1).factorization 2) * log 2 -
        localCost Y ((a+1).factorization 3) * log 3 ≤
      100/79 * (∑ p ∈ support (a+1), weakPivot (a+1) p) := by
  let n := a+1
  have hn : 1 < n := by unfold n; omega
  have hl := Beal.log_primes n (by omega) (support n) (support_center n)
  have hs : (∑ p ∈ support n,
      (Y * (n.factorization p * log p) +
        (Z-Y) * ((if 5 ≤ p ∧ 3 ≤ n.factorization p then (n.factorization p:ℝ) else 0) * log p) -
        (if p = 2 then localCost Y (n.factorization p) else 0) * log p -
        (if p = 3 then localCost Y (n.factorization p) else 0) * log p))
      ≤ 100/79 * (∑ p ∈ support n, weakPivot n p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpr := prime_support n p hp
    have hp3 : p = 3 → n.factorization p = 0 → 1 ≤ (if p = 3 then 1 else 0 : ℕ) :=
      fun e _ => by simp [e]
    have hlarge : 5 ≤ p → n.factorization p ≠ 1 ∧ (if p = 3 then 1 else 0 : ℕ) ≠ 1 :=
      fun h5 => ⟨(no_simple a p ha h hpr h5).1,by simp [show p ≠ 3 by omega]⟩
    unfold weakPivot weakJet
    have hlocal := mul_le_mul_of_nonneg_right
      (score_lower p (n.factorization p) (if p = 3 then 1 else 0) hpr hlarge hp3)
      (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpr.one_lt.le))
    unfold score at hlocal
    linarith only [hlocal]
  have h₂ := sum_cost n 2 (by simp [support]) (localCost Y)
  have h₃ := sum_cost n 3 (by simp [support]) (localCost Y)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hs
  rw [← hl,← highMass_support n,h₂,h₃] at hs
  exact hs

namespace Frame
variable {n : ℕ} (F : Frame n)

def WeakComparison : Prop :=
  ∃ V C : Fin F.count → ℝ,
    (∀ v, weakPivot n (F.below v) + F.w v*log 2 ≤ V v) ∧
    (∀ p ∈ support n, (∑ v with F.below v = p, F.μ v * C v) ≤ contact p) ∧
    (∑ v, F.μ v * (V v - 2*F.w v*(log 2/2))) ≤
      (79/50)*pointHeight n + archCost/2 +
      (∑ v, F.μ v * C v)/2 + log 12/8 * orderSquare

theorem aggregate_weak (h : F.WeakComparison) :
    (∑ p ∈ support n, weakPivot n p) ≤ (79/50)*pointHeight n + cost/2 := by
  obtain ⟨V,C,hV,hC,hmaster⟩ := h
  have hc : (∑ v, F.μ v*C v) ≤ contact 2 + contact 3 := by
    rw [F.group,← sum_contact (n := n)]
    exact sum_le_sum hC
  have hv : (∑ p ∈ support n, weakPivot n p) ≤
      ∑ v, F.μ v * (V v - 2*F.w v*(log 2/2)) := by
    rw [← F.collapse]
    apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (F.nonneg v)
    linarith only [hV v]
  rw [cost_split]
  linarith only [hv.trans hmaster,hc]

end Frame
end
end Mixed

/-- The weak localized master only on large restricted triples. -/
def MixedRestricted : Prop :=
  ∀ a : ℕ, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
    (∑ p ∈ Mixed.support (a+1), Mixed.weakPivot (a+1) p) ≤
      (79/50)*Mixed.pointHeight (a+1) + Mixed.cost/2

/-- The corresponding form with normalized finite place data. -/
def MixedRestrictedPlaces : Prop :=
  ∀ a : ℕ, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
    ∃ F : Mixed.Frame (a+1), F.Stable → F.WeakComparison

theorem mixedRestricted_of_places (h : MixedRestrictedPlaces) : MixedRestricted := by
  intro a ha hr hb
  obtain ⟨F,hF⟩ := h a ha hr hb
  exact F.aggregate_weak (hF (F.stable_of_numeric (Mixed.stable a ha hr hb)))

open Mixed

theorem mixedInput_of_restricted (h : MixedRestricted) : MixedInput := by
  intro a ha hr hb
  have h₁ := h a ha hr hb
  have h₂ := height_upper _ hb
  have h₃ := weakPivot_lower a ha hr
  unfold K
  linarith only [h₁,h₂,h₃]

theorem heightInput_of_restricted (h : MixedRestricted) : HeightInput :=
  heightInput_of_mixed (mixedInput_of_restricted h)

end Erdos137

#print axioms Erdos137.mixedRestricted_of_places
#print axioms Erdos137.heightInput_of_restricted
