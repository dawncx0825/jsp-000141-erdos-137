import ScalarFrameShiftWidths
import ScalarFramePlaces

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Erdos137.Up Erdos137.Relative
open scoped Classical BigOperators
noncomputable section
variable {K J : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [DecidableEq J] [Fintype J] {n : ℕ}
  (b : J → ℝ) (R : J → Coordinates n J → K) (z : J → ℕ)
  (A : Coordinates n J → Coordinates n J → 𝓞 K)
  (hi : ∀ i j, IsIntegral ℤ ((z i:K)*R i j)) (o : Option J → ℕ)
  {u : K} (hu : u^2=3) (l : ℕ) (j : FinitePlace K → Fin 12)

local notation "C" => Coordinates n J
local notation "G" => GraphIndex J (Coordinates n J)

def fullSize (K N : Type) [Field K] (b : J → ℝ) (W : ℝ) (σ : K →+* ℂ)
    (i : GraphIndex J N ⊕ N) := Real.exp W * baseSizes K N b σ i

theorem step_all (ho : Function.Injective o) (a : Option J) (W t : ℝ) :
    (∑ σ, (stepLog (graphRows R z A hi) o (fullSize K C b W) a σ + blockSize n a * t)) =
      blockSize n a * (Module.finrank ℚ K:ℝ) * (W+t) +
      (Module.finrank ℚ K:ℝ) * blockLength (measuredScale n b R z A hi (scheduled hu l j n o)) a := by
  have he (σ : K →+* ℂ) : stepLog (graphRows R z A hi) o (fullSize K C b W) a σ =
      stepLog (graphRows R z A hi) o (baseSizes K C b) a σ + blockSize n a * W :=
    step_shift _ _ ho _ (fun _ _ => Real.exp_pos _) W a σ
  have hh := all_places (stepLog (graphRows R z A hi) o (baseSizes K C b) a)
    (star_price (graphRows R z A hi) o (baseSizes K C b (Classical.arbitrary (K →+* ℂ))) a)
  rw [step_scheduled b R z A hi o hu l j ho a, ← hh]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  ring

variable [IsGalois ℚ K] {T : ℝ} (m : Mesh T) (N : ℕ)
  (q : Gal(K/ℚ) → ↥m.s → GraphIndex J (Coordinates n J) → ℕ)

theorem sweep_prediction (ho : Function.Injective o) (W t : ℝ) (h : Option J → ℝ) :
    (∑ a, h a * ((∑ σ, (stepLog (graphRows R z A hi) o (fullSize K C b W) a σ +
      blockSize n a * t)) - pureBeta m N o (coeRows (graphRows R z A hi)) q a)) =
      purePred n (Module.finrank ℚ K) (measuredScale n b R z A hi (scheduled hu l j n o))
        (pureBeta m N o (graphField R z A hi) q) (W+t) h := by
  unfold purePred
  refine sum_congr rfl fun a _ => ?_
  rw [step_all b R z A hi o hu l j ho]
  rfl

end
end Erdos137.Scalar.Frame.Polar
