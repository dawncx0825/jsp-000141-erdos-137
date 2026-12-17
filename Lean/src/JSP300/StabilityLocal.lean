import JSP300.Stability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos364.Stability
open Real
noncomputable section

def cp (p m : ℕ) : ℝ := if p = 2 ∨ p = 3 then (m:ℝ)-1 else m
def dp (p m : ℕ) : ℝ := if p = 3 then (m:ℝ)-3/2 else (m:ℝ)-1
def wt (p m : ℕ) : ℝ := factor (dp p m / cp p m) * cp p m

def integrand (c d w u : ℝ) : ℝ := min (2*w) (min (2*c/u) (w+d/u)) / u
def psi (c d w : ℝ) : ℝ :=
  (∫ u in (√3/8)..√3, integrand c d w u) - log 8 * w

theorem active_ratios (p m : ℕ) (hm : 2 ≤ m) :
    0 < cp p m ∧ 1/2 ≤ dp p m / cp p m ∧ dp p m / cp p m ≤ 1 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < cp p m := by unfold cp; split <;> linarith
  refine ⟨hp,?_⟩
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  by_cases h3 : p=3
  · simp only [cp,dp,h3,or_true,ite_true]
    constructor <;> linarith
  · simp only [cp,dp,h3,or_false,ite_false]
    split <;> constructor <;> linarith

end
end Erdos364.Stability
