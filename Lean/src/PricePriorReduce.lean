import PriceSignals
import PricePriorShadow
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open scoped Classical
noncomputable section
variable {E Y : Type} [Field E] [NumberField E] [Finite Y] [Nonempty Y]
  {B : Env Y} {v : FinPlace E} {κ : ℝ} {s d loss δ : ℝ}
  {T R : Test E B}
attribute [local instance] Erdos137.Relative.Joint.allProfiles

theorem reduced_loss [IsGalois ℚ E] (P : WindowPrice.System E) (hk : 0 < κ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hr : R.Pure)
    (hc : P.C.cost R + d ≤ P.C.cost T + δ)
    (hw : WarmUB v κ (T.scale s) (R.scale s) (s*d - loss)) :
    loss - s*δ ≤ P.C.cost T - (P.W v κ).cost T := by
  have hp : (R.scale s).Pure := by rw [Test.Pure,Test.all_scale]; exact hr
  have h₁ := P.recession_scale v hk hs.2 T
  have h₂ := hw.cost P hk
  have h₃ := P.dom v hk hp
  rw [P.C_scale_nonneg hs.1] at h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hc hs.1]

theorem WarmUB.rebate {D : Test E B}
    {x y : ℝ} (h : WarmUB v κ (T + D) T x) (h' : WarmUB v κ T R y) :
    WarmUB v κ (T + D) R (x+y) := by
  intro L
  rw [map_add]
  exact (h L).trans (h' L)

theorem WarmUB.supplement {U : Test E B} (h : WarmUB v κ T R d) :
    WarmUB v κ (T+U) (R+U) d := by
  rw [add_comm T,add_comm R]
  exact h.above U
end
end Erdos137.Price
#print axioms Erdos137.Price.reduced_loss
