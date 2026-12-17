import UpPersistence

namespace Erdos137.Up
open Real
noncomputable section

/-- The two independent half-mass estimates suffice. Only the flag
estimate needs a strict margin. -/
theorem pole_budget {s t W Δ ε P : ℝ}
    (hs : 0 < s) (ht : s ≤ t) (hW : 0 ≤ W) (he : 0 < ε)
    (hn : (t-s)*W ≤ ε*s)
    (hl : (2*Δ-ε/2)*s ≤ P) (hu : P ≤ (2*Δ+ε/2)*s) :
    2*((Δ-ε+ε/2)*s) ≤ (s-t)/2*W + P ∧
    -(Δ-ε)*s + s/2*W + P ≤ (Δ+W/2+2*ε)*s ∧
    ∀ A R : ℝ, A ≤ W/2 - 2*ε → R ≤ (Δ+ε/2)*s →
      -t/2*W + (s+t)/2*A + R ≤ (Δ-ε-ε/2)*s := by
  refine ⟨by linarith,by nlinarith,?_⟩
  intro A R hA hR
  have ht' := hs.trans_le ht
  linarith [mul_le_mul_of_nonneg_left hA (add_pos hs ht').le,
    mul_le_mul_of_nonneg_right ht hW, mul_le_mul_of_nonneg_right ht he.le]

end
end Erdos137.Up
#print axioms Erdos137.Up.pole_budget
