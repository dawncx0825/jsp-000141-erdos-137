import UpPolarTotals
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {σ L : Type} [Fintype σ] [Nonempty σ] [Fintype L] [Nonempty L]
    {n : ℕ}

theorem forced_pair (h : Fin n → ℝ) (g J Q : σ → Fin n → ℝ)
    (F R S D I : σ → ℝ) (H Y u B v overhead ε : ℝ)
    (hpay : v - (u*B - (𝔼 s, extraBill H h (J s) (Q s))/2 + overhead) ≤
      (𝔼 s, F s)/2 + (𝔼 s, R s)/2 - (𝔼 s, D s))
    (he : overhead ≤ ε)
    (hshift : (𝔼 s, (Y + H*(∑ i, (g s i-J s i))))/2 + u*B - ε ≤
      v + (𝔼 s, D s) - (𝔼 s, S s)) :
    (𝔼 s, (mainBill h (g s) (J s) - I s)) ≤
      (𝔼 s, (F s - S s - (Y + I s))) +
      (𝔼 s, (R s - S s - rearBill H h (g s) (Q s))) + 4*ε := by
  have hx : (𝔼 s, (mainBill h (g s) (J s) + rearBill H h (g s) (Q s))) =
      𝔼 s, (H * (∑ i, (g s i-J s i)) + extraBill H h (J s) (Q s)) :=
    expect_congr rfl fun s _ => two_bills _ _ _ _ _
  simp only [expect_sub_distrib,expect_add_distrib] at hx hshift ⊢
  linarith only [hx,hshift,he,hpay]

theorem averaged_pair (D F R : σ → L → ℝ) {ε : ℝ}
    (hp : ∀ l, (𝔼 s, D s l) ≤ (𝔼 s, F s l) + (𝔼 s, R s l) + 4*ε)
    (hf : ∀ s, (𝔼 l, F s l) ≤ ε) (hr : ∀ s, (𝔼 l, R s l) ≤ ε) :
    (𝔼 s, 𝔼 l, D s l) ≤ 6*ε := by
  have hx := expect_le_expect (s:=univ) fun l _ => hp l
  rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,
    expect_comm,expect_comm _ _ (fun l s => F s l),expect_comm _ _ (fun l s => R s l)] at hx
  have ha := expect_le (s:=univ) univ_nonempty fun s _ => hf s
  have hb := expect_le (s:=univ) univ_nonempty fun s _ => hr s
  linarith only [hx,ha,hb]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.forced_pair
#print axioms Erdos137.Calibration.averaged_pair
