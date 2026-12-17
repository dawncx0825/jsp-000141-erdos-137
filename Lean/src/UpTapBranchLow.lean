import ScalarFramePacketMarker
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up
open Erdos137.Scalar.Frame.Cold
open scoped Classical BigOperators
noncomputable section
variable {K P : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {n : ℕ}

theorem branch_lower {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {x : P → Fin n → Observation W}
    {h u : ℝ} {d : ℕ} {S : Finset P} {J : Sector} {y : Observation W}
    (b : Branch W e weight I x h d S J y) (hu : u ≤ h) :
    Branch W e weight I x u d S J y := by
  induction b with
  | leaf l r hw => exact .leaf l r hw
  | gate a he hd _ _ ht hc ih jh =>
    exact .gate a he hd ih jh ht (hc.mono (mul_le_mul_of_nonneg_left hu (by positivity)))
  | add _ _ ih jh => exact .add ih jh
  | smul _ z ih => exact .smul ih z
  | tap hy => exact .tap (hy.mono (mul_le_mul_of_nonneg_left hu (by positivity)))

end
end Erdos137.Taps
#print axioms Erdos137.Taps.branch_lower
