import PricePriorError
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles

theorem prior_depth (C u K : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ G : ℕ in atTop, 0 < G ∧
      ∀ (s T H z : ℝ), s = ((G:ℝ)^190)⁻¹ → T = (G:ℝ)^250 → H = (G:ℝ)^300 →
        z ≤ K * (G:ℝ)^40 → C * (1 + z) ≤ s*T ∧ u ≤ s*H := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C * (1 + K))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)] with G hg he hu
  have hp : 0 < (G:ℝ) := by positivity
  have h₁ : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  change C * (1 + K) ≤ (G:ℝ) at he
  change u ≤ (G:ℝ) at hu
  refine ⟨hg,?_⟩
  rintro s T H z rfl rfl rfl hz
  constructor
  · have hz' : 1 + z ≤ (1+K)*(G:ℝ)^40 := by
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ h₁) hz
    refine (mul_le_mul_of_nonneg_left hz' hc).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (he.trans (le_self_pow₀ h₁ (by decide : (20:ℕ) ≠ 0))) (by positivity)).trans_eq ?_
    field_simp
  refine (hu.trans (le_self_pow₀ h₁ (by decide : (110:ℕ) ≠ 0))).trans_eq ?_
  field_simp

end
end Erdos137.Price
#print axioms Erdos137.Price.prior_depth
