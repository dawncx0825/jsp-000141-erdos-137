import UpTensorCrop
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

variable (d p : A → ℝ) (f : (A → ℝ) → ℝ) (μ b M R : ℝ)
def discrepancy (y : A → ℝ) := f y - price p y

def sweep (ε : ℝ) (l u : A → ℝ) :=
  f u - f l ≤ (𝔼 j, (u j - l j)*(p j + R)) + ε

theorem crop {ε δ τ : ℝ} (hb : 0 ≤ b) (hm : b ≤ M) (hr : 0 ≤ R)
    (hz : ∀ j, |d j-μ| ≤ M) (hp : ∀ j, |p j| ≤ M)
    (ht : (𝔼 j, outside b (d j-μ)) ≤ τ)
    (h₀ : f d ≤ f (fun j => max (d j) (μ-b)))
    (h₁ : f (fun j => min (d j) (μ+b)) ≤ f d)
    (hs : sweep p f R ε (fun _ => μ-b) (fun j => max (d j) (μ-b)))
    (he : sweep p f R ε (fun j => min (d j) (μ+b)) (fun _ => μ+b))
    (hL : discrepancy p f (fun _ => μ-b) ≤ δ)
    (hU : -δ ≤ discrepancy p f (fun _ => μ+b)) :
    |discrepancy p f d| ≤ δ + ε + 2*b*R + (M*R+M*M)*τ := by
  have hM := hb.trans hm
  have ht' : (𝔼 j, boundAt μ b M R (d j)) ≤ 2*b*R + (M*R+M*M)*τ := by
    simp only [boundAt,expect_add_distrib,expect_const univ_nonempty,← mul_expect]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity))
  have h₂ := (expect_le_expect (s:=univ) fun j _ =>
    (overshoot hb hm hr (hz j) (hp j)).1).trans ht'
  have h₃ := (expect_le_expect (s:=univ) fun j _ =>
    (overshoot hb hm hr (hz j) (hp j)).2).trans ht'
  simp only [expect_add_distrib,expect_sub_distrib] at h₂ h₃
  unfold discrepancy price at hL hU ⊢
  unfold sweep at hs he
  exact abs_le.mpr ⟨by linarith only [hU,h₁,he,h₃],by linarith only [hL,h₀,hs,h₂]⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.crop
