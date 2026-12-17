import UpTensorPacked
import UpTensorShift

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)

def plain (t : ℝ) := batch c (fun u => datum (Φ u))
  (fun u j => (ha u j).mono (c u).le) T (fun _ => t)

variable [Nonempty (Word m)]

theorem uniform_cost (hM : ∀ i, IsUnit (M i)) (t : ℝ) :
    W₀.C.cost (pack M c Φ ha T (fun _ => t)) = W₀.C.cost (plain c Φ ha T t) := by
  refine W₀.C_transfer.cost_congr fun L => ?_
  unfold pack plain
  rw [batch_read,batch_read]
  refine congrArg (_ ⊔ ·) (Finset.sup_congr rfl fun u _ => ?_)
  exact uniform_taps M L (c u) (Φ u) hM (fun j => (ha u j).mono (c u).le) t

theorem measured_mono {ω : ℝ} (hω : 0 < ω) (base : ℝ) :
    Monotone (measured M c Φ ha T W₀ ω base) := by
  intro d H h
  exact sub_le_sub
    (div_le_div_of_nonneg_right (pack_mono M c Φ ha T W₀ h) (by positivity)) le_rfl

omit [Nonempty (Word m)] in
theorem pack_mix {s t : ℝ} (hst : s+t = 1) (d : Word m → ℝ) (x y : ℝ) :
    Test.Mix s t (pack M c Φ ha T (fun j => x + d j)) (pack M c Φ ha T (fun j => y + d j))
      (pack M c Φ ha T (fun j => (s*x+t*y) + d j)) := by
  unfold pack batch
  refine Test.Mix.add ?_ (Test.Mix.sum fun u _ => Test.Mix.sum fun j _ => .run ?_)
  · convert Test.Mix.refl T t using 1
    linarith
  nlinarith [congrArg (fun v => v*d j) hst]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.uniform_cost
#print axioms Erdos137.Calibration.measured_mono
#print axioms Erdos137.Calibration.pack_mix
