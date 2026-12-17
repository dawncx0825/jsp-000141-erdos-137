import GeomStripSlot
import GeomPadToll
import GeomWeightFrame

/- One choice of all intermediate levels. The allowance B includes
   the offsets of the original physical windows and of the potential.
   The variable T controls only the widths of the gaps. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Prelude
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ : ℝ}

structure Fit (P : Mux K A J D N) (i : D) (γ : Fin (N+1) → ℝ)
    (T u B r₀ : ℝ) where
  h : ℕ → ℝ
  φ : ℕ → ℝ
  δ : ℕ → ℝ
  positive : 0 < r₀
  budget : 0 < B
  margin : 0 < u
  narrow : u ≤ 1
  late : P.start i + 1 < T
  base : r₀ ≤ (P.base i).lo
  root_lo : (P.base i).lo ≤ root P T i
  root_hi : root P T i ≤ (P.base i).hi
  clear : ∀ j < N+2, B/8 ≤ top P T i (j+1)
  far : ∀ j < N+2, 3*B ≤ step P T i j*u
  amount : ∀ j < N+2, |inc P T i γ j| ≤ B/4*r₀
  taps : ∀ j < N+2, |h j - top P T i (j+1)| ≤ B/16
  costs : ∀ j < N+2, 0 ≤ φ j ∧ φ j ≤ B/16*r₀
  diff : ∀ j < N+2, |δ j| ≤ B/2*r₀

namespace Fit
variable (a : Fit P i γ T u B r₀)

include a in
theorem lower (j : ℕ) : r₀ ≤ freq P T i j :=
  (a.base.trans a.root_lo).trans (mono P T i a.root_hi (Nat.zero_le j))

include a in
theorem close (j : ℕ) (hj : j < N+2) :
    |gap P T i γ j - step P T i j| ≤ B/4 := by
  rw [gap,add_sub_cancel_left,abs_div,abs_of_pos (a.positive.trans_le (a.lower j))]
  exact (div_le_iff₀ (a.positive.trans_le (a.lower j))).mpr
    ((a.amount j hj).trans (mul_le_mul_of_nonneg_left (a.lower j)
      (by linarith only [a.budget])))

include a in
theorem wide (j : ℕ) (hj : j < N+2) : 2*B ≤ gap P T i γ j*u := by
  have h := (abs_le.mp (a.close j hj)).1
  have he := mul_le_mul_of_nonneg_right h a.margin.le
  have hm := mul_le_mul_of_nonneg_left a.narrow a.budget.le
  linarith only [he,hm,a.far j hj,a.budget]

include a in
theorem sep (j : ℕ) (hj : j < N+2) : 0 < gap P T i γ j := by
  exact pos_of_mul_pos_left ((by linarith only [a.budget] : 0 < 2*B).trans_le
    (a.wide j hj)) a.margin.le

include a in
theorem score (j : ℕ) (hj : j < N+2) : 0 ≤ gap P T i γ j * freq P T i j + a.δ j := by
  have hg : B/2 ≤ gap P T i γ j := by
    have hm := mul_le_mul_of_nonneg_left a.narrow (a.sep j hj).le
    linarith only [a.wide j hj,hm,a.budget]
  have hs := mul_le_mul hg (a.lower j) a.positive.le (a.sep j hj).le
  linarith only [hs,(abs_le.mp (a.diff j hj)).1]

def floor (P : Mux K A J D N) (T B : ℝ) (i : D) : ℕ → ℝ
  | 0 => top P T i 0
  | j+1 => top P T i (j+1) - B/8

def pot : ℕ → ℝ
  | 0 => 0
  | j+1 => a.φ j

theorem headroom (j : ℕ) (hj : j < N+2) :
    floor P T B i (j+1) + a.pot (j+1)/r₀ ≤ top P T i (j+1) - B/16 := by
  rw [floor,pot]
  have hs := (div_le_iff₀ a.positive).mpr (a.costs j hj).2
  linarith only [hs]

def strip : Strip (N+2) u B where
  r₀ := r₀
  t := top P T i
  gap := gap P T i γ
  h := a.h
  f := floor P T B i
  φ := a.pot
  l := freq P T i
  δ := a.δ
  pos := a.positive
  margin := a.margin.le
  budget := a.budget.le
  lo j _ := a.lower j
  mono _ _ h _ := mono P T i a.root_hi h
  close := a.close
  sep := a.sep
  wide := a.wide
  small := a.diff
  score := a.score
  start := rfl
  flat := rfl
  positive j hj := by
    cases j with
    | zero => exact sq_nonneg _
    | succ j => exact sub_nonneg.mpr (a.clear j hj)
  nonneg j hj := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact (a.costs j hj).1
  below j _ := by
    cases j with
    | zero => exact sub_le_self _ (by linarith only [a.budget])
    | succ j => exact le_rfl
  above j hj := by
    cases j with
    | zero => rw [floor,pot,zero_div]; linarith only [a.budget]
    | succ j => linarith only [a.headroom j hj,a.budget]
  tap j hj := by linarith only [a.headroom j hj,(abs_le.mp (a.taps j hj)).1]
  upper j hj := by linarith only [(abs_le.mp (a.taps j hj)).2,a.budget]

theorem band_lo (j : Fin N) : (P.band i j).lo ≤ a.strip.l (j.val+1) := by
  change (bandAt (P.base i) j.val).lo ≤ freq P T i (j.val+1)
  cases j.val with
  | zero => rw [bandAt_zero]; exact a.root_lo
  | succ j => exact le_rfl

theorem band_hi (j : Fin N) : a.strip.l (j.val+1+1) ≤ (P.band i j).hi :=
  (lo_succ (P.base i) j.val).le

theorem room (j : Fin N) : a.strip.f (j.val+1+1) + a.strip.φ (j.val+1+1)/r₀ ≤
    (P.start i - j.val)*T := by
  refine (a.headroom (j.val+1) (by omega)).trans ?_
  rw [top]
  push_cast
  linarith only [a.budget]

theorem edge (j : Fin (N+2)) : a.strip.column.d j.val =
    increment (split (portion T (P.start i))
      (fun k => P.floorScore 1 T i + (P.coeffScore 1 T i k + γ k))) j :=
  translated P T i a.late γ j (a.positive.trans_le (a.lower j.val))

end Fit
end Erdos137.Relative.Multiplex.Prelude
#print axioms Erdos137.Relative.Multiplex.Prelude.Fit.strip
#print axioms Erdos137.Relative.Multiplex.Prelude.Fit.edge
