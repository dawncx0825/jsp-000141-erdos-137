import UpTensorChoose
namespace Erdos137.Calibration
open Filter
noncomputable section

theorem eventual_gap {H η : ℝ} (hH : 0 ≤ H) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M R ε δ : ℝ, 0 ≤ M → M ≤ ((x:ℝ)^4)^k → R ≤ M →
      R ≤ x → ε ≤ (x:ℝ)^7 → δ ≤ (x:ℝ)^7 →
      2 * remainder H ((x:ℝ)^2) M R ε δ < ((x^8 : ℕ):ℝ)*η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (growth H hH k),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(4*H+6)/η)),
    eventually_gt_atTop (0:ℕ)] with x hg ht hx
  intro M R ε δ hm hb hr hR he hd
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp ht)
    (by positivity : 0 < (x:ℝ)^7)
  push_cast
  linarith only [hg M R ε δ hm hb hr hR he hd,show 2*(4*H+6)*(x:ℝ)^7 < (x:ℝ)^8*η by
    convert hh using 1; ring]

theorem eventual_dilution {H η C : ℝ} (hη : 0 < η) (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ m : ℕ, G ≤ m →
      (m:ℝ)⁻¹ * (H/2) * n * C ≤ η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (H/2*n*C/η)),
    eventually_gt_atTop (0:ℕ)] with G ht hG
  intro m hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le hG hm
  have hq : H/2*n*C/η ≤ (m:ℝ) := ht.trans (by exact_mod_cast hm)
  rw [mul_assoc,mul_assoc,inv_mul_le_iff₀ hp]
  convert (div_le_iff₀ hη).mp hq using 1
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.eventual_gap
#print axioms Erdos137.Calibration.eventual_dilution
