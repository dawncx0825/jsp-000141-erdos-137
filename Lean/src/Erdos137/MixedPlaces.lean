import Erdos137.MixedMaster
import Erdos137.MixedCosts

namespace Erdos137
open Real Finset
namespace Mixed
noncomputable section

/-- Finite places over the rational support, with their absolute local
degree weights. Flags with zero weight may receive an arbitrary index. -/
structure Frame (n : ℕ) where
  count : ℕ
  below : Fin count → ℕ
  index : Fin count → Fin 12
  μ : Fin count → ℝ
  nonneg : ∀ v, 0 ≤ μ v
  supported : ∀ v, below v ∈ support n
  normalized : ∀ p ∈ support n, ∑ v with below v = p, μ v = 1
  wedge : ∀ j, (∑ v with index v = j,
    μ v * (proximity (below v) (n.factorization (below v)) * log (below v))) ≤
    pointHeight n + log 2/2

namespace Frame
variable {n : ℕ} (F : Frame n)

def w (v : Fin F.count) : ℝ :=
  weight (F.below v) (n.factorization (F.below v))*log (F.below v)

def Stable : Prop :=
  ∀ j, (∑ v with F.index v = j, F.μ v * F.w v) < (∑ v, F.μ v * F.w v)/2

/-- The relative comparison, before integration of the pivot lower bounds.
The normalization is the one after selecting the identity embedding of
the base field and multiplying the comparison by two. -/
def Comparison : Prop :=
  ∃ V C : Fin F.count → ℝ,
    (∀ v, pivot n (F.below v) + F.w v*log 2 ≤ V v) ∧
    (∀ p ∈ support n, (∑ v with F.below v = p, F.μ v * C v) ≤ contact p) ∧
    (∑ v, F.μ v * (V v - 2*F.w v*(log 2/2))) ≤
      (79/50)*pointHeight n + archCost/2 +
      (∑ v, F.μ v * C v)/2 + log 12/8 * orderSquare

theorem group (f : Fin F.count → ℝ) :
    (∑ v, f v) = ∑ p ∈ support n, ∑ v with F.below v = p, f v := by
  exact (sum_fiberwise_of_maps_to (g := F.below) (t := support n)
    (s := univ) (fun v _ => F.supported v) f).symm

theorem collapse (f : ℕ → ℝ) :
    (∑ v, F.μ v * f (F.below v)) = ∑ p ∈ support n, f p := by
  rw [F.group]
  apply sum_congr rfl
  intro p hp
  calc
    _ = ∑ v with F.below v = p, F.μ v * f p := by
      apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = f p := by rw [← sum_mul,F.normalized p hp,one_mul]

theorem sum_w : (∑ v, F.μ v * F.w v) = totalWeight n :=
  F.collapse (fun p => weight p (n.factorization p)*log p)

theorem flag_upper (j : Fin 12) :
    (∑ v with F.index v = j, F.μ v * F.w v) ≤ (pointHeight n + log 2/2)/4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (F.wedge j) (by norm_num : (0:ℝ) ≤ 4))
  rw [sum_div]
  apply sum_le_sum
  intro v _
  have hlog := log_nonneg (show (1:ℝ) ≤ F.below v by
    exact_mod_cast (prime_support n _ (F.supported v)).one_lt.le)
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (weight_bounds (F.below v) (n.factorization (F.below v))).2 hlog) (F.nonneg v)
  unfold w
  linarith only [hw]

theorem stable_of_numeric
    (h : (pointHeight n + log 2/2)/4 < totalWeight n/2) : F.Stable := by
  intro j
  rw [F.sum_w]
  exact (F.flag_upper j).trans_lt h

theorem sum_contact :
    (∑ p ∈ support n, contact p) = contact 2 + contact 3 := by
  have h : ∀ p : ℕ, contact p =
      (if p = 2 then contact 2 else 0) + (if p = 3 then contact 3 else 0) := by
    intro p
    by_cases h₂ : p = 2
    · subst p; norm_num
    by_cases h₃ : p = 3
    · subst p; norm_num
    simp [contact,h₂,h₃]
  rw [sum_congr rfl (fun p _ => h p)]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [support]

theorem aggregate (h : F.Comparison) :
    (∑ p ∈ support n, pivot n p) ≤ (79/50)*pointHeight n + cost/2 := by
  obtain ⟨V,C,hV,hC,hmaster⟩ := h
  have hc : (∑ v, F.μ v*C v) ≤ contact 2 + contact 3 := by
    rw [F.group,← sum_contact (n := n)]
    exact sum_le_sum hC
  have hv : (∑ p ∈ support n, pivot n p) ≤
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

/-- Remaining geometric input. It includes construction of the finite
place data with the wedge estimate, the orbit facts used by stability,
the relative spectral comparison and the pointwise pivot estimates. -/
def MixedRelative : Prop :=
  ∀ n : ℕ, 1 < n → ∃ F : Mixed.Frame n, F.Stable → F.Comparison

theorem mixedMaster_of_relative (h : MixedRelative) : MixedMaster := by
  intro n hn hs
  obtain ⟨F,hF⟩ := h n hn
  exact F.aggregate (hF (F.stable_of_numeric hs))

theorem mixedInput_of_relative (h : MixedRelative) : MixedInput :=
  mixedInput_of_master (mixedMaster_of_relative h)

theorem heightInput_of_relative (h : MixedRelative) : HeightInput :=
  heightInput_of_mixed (mixedInput_of_relative h)

end Erdos137

#print axioms Erdos137.mixedMaster_of_relative
#print axioms Erdos137.heightInput_of_relative
