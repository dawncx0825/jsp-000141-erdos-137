import UpPredict

namespace Erdos137.Up
open Finset Erdos137.Scalar Real
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] (o : I → ℕ)

def upperIndex := ∑ i, o i

theorem upperIndex_ge (i : I) : (o i:ℝ) ≤ upperIndex o := by
  exact_mod_cast single_le_sum (f:=o) (fun _ _ => Nat.zero_le _) (mem_univ i)

def spacing (D : ℝ) := 3*D + 2

def increment (D : ℝ) (i : I) := (upperIndex o + (1:ℝ) - o i) * spacing D

def diffDepth (D : ℝ) := (upperIndex o + (2:ℝ)) * spacing D

/-- The same increments work for neutral, discounted and flagged rows.
All allowed perturbations leave more than a unit of unused depth. -/
theorem depths (D : ℝ) (hD : 0 ≤ D) :
    (∀ i (x : ℝ), |x| ≤ D → 1 < increment o D i + x ∧
      increment o D i + x + 1 < diffDepth o D) ∧
    (∀ i j, o i < o j → ∀ x y : ℝ, |x| ≤ D → |y| ≤ D →
      increment o D j + y + 1 < increment o D i + x) := by
  have hp : 0 < spacing D := by unfold spacing; positivity
  have hg : 2*D+1 < spacing D := by unfold spacing; linarith
  constructor
  · intro i x hx
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    have h := mul_le_mul_of_nonneg_right (upperIndex_ge o i) hp.le
    have hn : 0 ≤ (o i:ℝ)*spacing D := by positivity
    unfold increment diffDepth
    constructor <;> linarith
  intro i j hj x y hx hy
  have he : (o i:ℝ) + 1 ≤ o j := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_right he hp.le
  unfold increment
  linarith only [hh,(abs_le.mp hx).1,(abs_le.mp hy).2,hg]

theorem depth_bound (d : I → ℝ) (b : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ b ≤ D ∧ ∀ i, |d i| ≤ D := by
  have hp : 0 ≤ ∑ i, |d i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|b| + ∑ i, |d i|,by positivity,(le_abs_self _).trans (le_add_of_nonneg_right hp),fun i => ?_⟩
  exact (single_le_sum (f:=fun j => |d j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left (abs_nonneg _))

end
end Erdos137.Up
#print axioms Erdos137.Up.depths
