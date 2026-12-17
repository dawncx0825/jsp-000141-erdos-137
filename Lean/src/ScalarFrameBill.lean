import ScalarFrameCoordinate
import ScalarFrameFee

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section

variable {E S C X : Type} [Field E] [NumberField E] {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {ts : List (Row E S N)} (R : Rack ts T B hb)

def levelAmount (v : InfinitePlace E) (s : S) (h l : ℕ) :=
  ∑ j : Fin ts.length,
    let q := fun i : Fin (2*N+1) => (T (j.val*(2*N+1)+i.val)).orderAt s
    logVol (fun i : Live q h => evaluate v (normEquiv (B v) (hb v)) ((R j).R l i.val))

theorem levelAmount_limit (v : InfinitePlace E) (s : S) (h : ℕ) :
    Tendsto (levelAmount R v s h) atTop (𝓝 0) := by
  have hl : Tendsto (levelAmount R v s h) atTop (𝓝 (∑ _ : Fin ts.length, (0:ℝ))) := by
    unfold levelAmount
    exact tendsto_finsetSum _ fun j _ => (R j).vol v _ _
  simpa using hl

namespace Stage
variable {A : Chain E (Space E N) (S × ℕ)} (P : Stage A T D B hb m d)

def adjustment (v : InfinitePlace E) (s : S) (h l : ℕ) :=
  levelAmount P.rest v s h l - levelAmount P.first v s h l

theorem adjustment_limit (v : InfinitePlace E) (s : S) (h : ℕ) :
    Tendsto (P.adjustment v s h) atTop (𝓝 0) := by
  unfold adjustment
  simpa only [sub_zero,Pi.sub_def] using
    (levelAmount_limit P.rest v s h).sub (levelAmount_limit P.first v s h)

variable [Fintype S]

def fees (Z : ℕ) (weight : InfinitePlace E → S → ℝ) (l : ℕ) :=
  ∑ v, ∑ s, weight v s * ∑ h ∈ range Z, P.adjustment v s (h+1) l

theorem fees_limit (Z : ℕ) (weight : InfinitePlace E → S → ℝ) :
    Tendsto (P.fees Z weight) atTop (𝓝 0) := by
  have hl : Tendsto (P.fees Z weight) atTop
      (𝓝 (∑ v, ∑ s, weight v s * ∑ _ ∈ range Z, (0:ℝ))) := by
    unfold fees
    refine tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun s _ => ?_
    exact Tendsto.const_mul (weight v s) (tendsto_finsetSum _
      (fun h _ => P.adjustment_limit v s (h+1)))
  simpa using hl

end Stage
end
end Erdos137.Scalar.Frame
