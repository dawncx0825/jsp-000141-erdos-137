import GeomNodeChain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Quantitative continuity on a smaller Siegel disk. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset Real
variable {I : Type} [Fintype I]

def size (x : Vec I) := √(energy x)

theorem size_nonneg (x : Vec I) : 0 ≤ size x := sqrt_nonneg _
@[simp] theorem size_bar (x : Vec I) : size (bar x) = size x := by simp [size]
@[simp] theorem size_sq (x : Vec I) : size x ^ 2 = energy x := sq_sqrt (energy_nonneg _)

theorem size_pos {x : Vec I} (hx : x ≠ 0) : 0 < size x := by
  unfold size energy
  rw [dot_bar]
  exact sqrt_pos.mpr (lt_of_le_of_lt (sum_nonneg fun _ _ => sq_nonneg _) (strict_zero x hx))

theorem dot_bound (x y : Vec I) : |dot x y| ≤ size x * size y := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ =>
    (Complex.abs_re_le_norm (x i * y i)).trans_eq (norm_mul _ _))).trans ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _) (size_nonneg _))
  rw [mul_pow, size_sq, size_sq, energy, energy, dot_bar, dot_bar]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem size_add (x y : Vec I) : size (x+y) ≤ size x + size y := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (size_nonneg _))
  rw [size_sq, add_sq, size_sq, size_sq]
  have h : dot x (bar y) ≤ size x * size y := by
    simpa using (le_abs_self _).trans (dot_bound x (bar y))
  simp only [energy, bar_add, dot_add_l, dot_add_r]
  rw [dot_symm y (bar x), bar_dot x y]
  linarith only [h]

def Margin (Z : Mat I) (ρ : ℝ) := ∀ x, size (run Z x) ≤ (1-ρ) * size x

variable {Z Y : Mat I} {ρ ε M : ℝ}

theorem Margin.strict (h : Margin Z ρ) (hρ : 0 < ρ) : Strict Z := by
  intro x hx
  have he : size (run Z x) < size x := by
    linarith only [h x, mul_pos hρ (size_pos hx)]
  have := pow_lt_pow_left₀ he (size_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  simpa only [size_sq, energy, dot_bar, run_act] using this

theorem Margin.solution_bound (h : Margin Z ρ) (hz : Strict Z) (W : Vec I) :
    ρ * size (solution Z hz W) ≤ size W := by
  let v := solution Z hz W
  have hh := size_add W (-run Z (bar v))
  have he : W + -run Z (bar v) = v := by
    have := sol_eq hz W
    change W = v + run Z (bar v) at this
    rw [this]
    abel
  rw [he, show size (-run Z (bar v)) = size (run Z (bar v)) by rw [size, energy_neg]; rfl] at hh
  have h₁ := h (bar v)
  rw [size_bar] at h₁
  change ρ * size v ≤ _
  linarith only [hh,h₁]

theorem Margin.perturb (h : Margin Z ρ) (hε : ε ≤ ρ/2)
    (hy : ∀ x, size (run Y x - run Z x) ≤ ε * size x) : Margin Y (ρ/2) := by
  intro x
  have he := size_add (run Y x - run Z x) (run Z x)
  rw [sub_add_cancel] at he
  linarith only [he, hy x, h x, mul_le_mul_of_nonneg_right hε (size_nonneg x)]

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Margin.perturb
