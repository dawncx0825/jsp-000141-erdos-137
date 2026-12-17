import ContactPrism
import ContactSum

namespace Erdos137.Mixed
open NumberField Real OAI.NumberTheory.Beal.Jets Set
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  (P : Prism p F) (σ : F →+* ℂ_[p]) (r : 𝓞 F)

theorem profile_nonneg (t : ℝ) : 0 ≤ profile t := by
  unfold profile layer
  exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem profile_separated {h : ℝ} (hu : 25 ≤ 3*h) (t : ℝ) :
    profile t * profile (h*t) = 0 := by
  by_cases ht : t ∈ Ioc (3/25:ℝ) 1
  · have h1 : 1 < h*t := by nlinarith [ht.1]
    rw [profile_zero (t := h*t) (fun h => h1.not_ge h.2), mul_zero]
  · rw [profile_zero ht, zero_mul]

def slotProduct (p : ℝ) (s j : ℕ) :=
  ∫ t in (1/p)..1, profile (t/p^s) * profile (p^j*(t/p^s))

def slotWeight (s j : ℕ) :=
  if j ≤ s then P.w (s,σ) (P.eta (s-j,σ)) else 0

/-- The six possible pairs in a single embedding, indexed by their positive
shift difference and larger shift. The other six summands have weight zero. -/
def prismContact :=
  ∑ j ∈ Finset.range 3, ∑ s ∈ Finset.range 4,
    slotWeight P σ s (j+1) * slotProduct p.val s (j+1)

def layerPrice (p : ℕ) : ℝ := if p = 2 ∨ p = 3 then log p / 2 else 0

private theorem slot_price (hr : r^2 = 3) (s j : ℕ) (hj : 0 < j) :
    slotWeight P σ s j * slotProduct p.val s j ≤
      layerPrice p.val * slotOverlap p.val ((p.val:ℝ)^j) s := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hn : 0 ≤ layerPrice p.val := by
    unfold layerPrice
    split
    · exact div_nonneg (log_nonneg hp.le) (by norm_num)
    · exact le_rfl
  change _ ≤ layerPrice p.val * (((p.val:ℝ)^s)⁻¹ * slotProduct p.val s j)
  by_cases hu : 3*p.val^j < 25
  · have hu' : 0 ≤ slotProduct p.val s j := by
      apply intervalIntegral.integral_nonneg_of_forall
      · exact div_le_self zero_le_one hp.le
      · intro t
        exact mul_nonneg (profile_nonneg _) (profile_nonneg _)
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hu'
    unfold slotWeight
    split
    · rename_i h
      have hw := prism_contact P σ r hr (s-j) j hj hu
      rw [Nat.sub_add_cancel h] at hw
      unfold layerPrice
      split_ifs at hw ⊢ <;> simpa using hw
    · exact div_nonneg hn (by positivity)
  · have hh : (25:ℝ) ≤ 3*(p.val:ℝ)^j := by exact_mod_cast (le_of_not_gt hu)
    simp [slotProduct, profile_separated hh]

theorem prismContact_le (hr : r^2 = 3) : prismContact P σ ≤ contact p.val := by
  have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.two_le
  have hpow (k : ℕ) := pow_pos (show 0 < (p.val:ℝ) by linarith) k
  calc
    _ ≤ ∑ j ∈ Finset.range 3, ∑ s ∈ Finset.range 4,
        layerPrice p.val * slotOverlap p.val ((p.val:ℝ)^(j+1)) s :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun s _ =>
        slot_price P σ r hr s (j+1) (Nat.succ_pos _)))
    _ = contact p.val := by
      simp only [← Finset.mul_sum,slotOverlap_sum hp (hpow _)]
      by_cases h : p.val = 2 ∨ p.val = 3
      · rw [← baseContact_contact p.val 1 2 p.prop (by decide) (fun _ => ⟨rfl,rfl⟩)
          (by omega), baseContact_eq _ _ _ p.prop (by decide)]
        simp [Finset.sum_range_succ,layerPrice,h]
      · simp [layerPrice,contact,mt Or.inl h, mt Or.inr h]

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.prismContact_le
