import ShiftFixed
import ShiftPairStable
import ShiftBilinOps

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair MeasureTheory
noncomputable section
variable {M : ℕ} {x Y : ℝ} {F G : Rows}

def stationary (M : ℕ) (x : ℝ) (F : Rows) := ∀ j ∈ tags M, compact x (F j)

theorem stationary.logs (hf : stationary M x F) (hx : 1 ≤ x) (hy : x ≤ Y) :
    Pair.logSum 1 Y M (vals F) = Pair.logSum 1 x M (vals F) := by
  exact sum_congr rfl fun j hj => (hf j hj).integral_eq hx hy (fun u => u)

theorem stationary.ranks (hf : stationary M x F) (hx : 1 ≤ x) (hy : x ≤ Y) :
    rankSum 1 Y M (vals F) = rankSum 1 x M (vals F) := by
  exact sum_congr rfl fun j hj => (hf j hj).integral_eq hx hy (fun u => u^2)

theorem stationary.bilin_eq (hf : stationary M x F) (hg : stationary M x G)
    (hx : 1 ≤ x) (hy : x ≤ Y) : bilin M 1 Y F G = bilin M 1 x F G := by
  have ha : archForm M 1 Y F G = archForm M 1 x F G := by
    unfold archForm
    refine sum_congr rfl fun j hj => ?_
    rw [(hf j hj).kernel_eq (hg j hj) hy,(hf _ (mirror_mem hj)).kernel_eq (hg j hj) hy]
  unfold bilin momentsForm
  rw [ha,hf.logs hx hy,hg.logs hx hy,hf.ranks hx hy,hg.ranks hx hy,
    polarized_stable hx hy (f := vals G) (g := vals F)
      (fun j hj => (hg j hj).1) (fun j hj => (hf j hj).1)]

theorem stationary.W_eq (hf : stationary M x F) (hx : 1 ≤ x) (hy : x ≤ Y) :
    W M 1 Y F = W M 1 x F := by rw [W,W,hf.bilin_eq hf hx hy]

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.stationary.bilin_eq
#print axioms Erdos137.Shift.Band.stationary.W_eq
