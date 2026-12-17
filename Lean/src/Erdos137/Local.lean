import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.Jets.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix

namespace Erdos137.Beal
noncomputable section

/-- An integral slope of valuation at least two has first coefficient
of valuation at least half of its value. -/
theorem integerJet (p : ℕ) [Fact p.Prime] (t : ℤ) (ht : t ≠ 0)
    (he : 2 ≤ padicValInt p t) :
    JBound (t : PadicAlgCl p) (padicValInt p t : ℝ) ((padicValInt p t : ℝ)/2) := by
  have he' : (2 : ℝ) ≤ padicValInt p t := by exact_mod_cast he
  exact (JExact.intCast (p := p) ht).bound.mono le_rfl (by linarith)

/-- A flag with first row (i,1) and second row (-1,0). -/
def atIndex (i : ℤ) (w c : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c) : Flag where
  mat := !![i, 1; -1, 0]
  det := by simp [Matrix.det_fin_two]
  w := w
  c := c
  d := c/2
  w_nonneg := hw
  c_nonneg := hc
  d_le := by linarith

variable {K : Type} [Field K] [NumberField K]

def point (X n : ℤ) : Fin 2 → K := ![(n : K)*X, (n : K)]

omit [NumberField K] in
theorem slope_eq (i X n : ℤ) (hn : (n : K) ≠ 0)
    (w c : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c) :
    (atIndex i w c hw hc).slope (point (K := K) X n) = ((i-X : ℤ) : K) := by
  simp [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, atIndex, point]
  field_simp

theorem fits (v : FinPlace K) (i X n : ℤ) (hn : (n : K) ≠ 0)
    (h : i-X ≠ 0) (he : 2 ≤ padicValInt v.resPrime.val (i-X))
    (w c : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hc' : c / Real.log v.resPrime.val = padicValInt v.resPrime.val (i-X)) :
    (atIndex i w c hw hc).Fits v (point (K := K) X n) := by
  constructor
  · simp [Flag.pivot, Flag.β, atIndex, point, hn]
  · rw [slope_eq i X n hn, map_intCast]
    change JBound _ (c / Real.log v.resPrime.val) (c / 2 / Real.log v.resPrime.val)
    rw [div_right_comm, hc']
    exact integerJet _ _ h he

theorem fitsZero (v : FinPlace K) (i X n : ℤ) (hn : (n : K) ≠ 0) :
    (atIndex i 0 0 le_rfl le_rfl).Fits v (point (K := K) X n) := by
  constructor
  · simp [Flag.pivot, Flag.β, atIndex, point, hn]
  · rw [slope_eq i X n hn, map_intCast]
    change JBound _ ((0:ℝ) / Real.log v.resPrime.val) (0 / 2 / Real.log v.resPrime.val)
    simp only [zero_div]
    exact JBound.intCast _

end
end Erdos137.Beal
