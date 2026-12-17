import GeomHermiteSquare
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- Solvability and positivity of the real quadratic cost.
   The hypothesis is strict Euclidean contraction tested on vectors. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped ComplexConjugate
variable {ν : Type} [Fintype ν]

def Strict (Z : ν → ν → ℂ) : Prop :=
  ∀ x : ν → ℂ, x ≠ 0 → (∑ i, ‖act Z x i‖ ^ 2) < ∑ i, ‖x i‖ ^ 2

private theorem scalar_pos (x y : ℂ) : 0 ≤ ‖x‖^2 + ‖y‖^2 + 2 * (x*y).re := by
  have hl : -(‖x‖ * ‖y‖) ≤ (x * y).re := by
    rw [← norm_mul]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem Strict.positive {Z : ν → ν → ℂ} (hz : Strict Z) : Positive Z := by
  intro x
  rw [dot_bar]
  by_cases hx : x = 0
  · simp [hx, dot]
  have h := sum_nonneg (s := univ) (fun i _ => scalar_pos (x i) (act Z x i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  unfold dot
  linarith only [h, hz x hx]

def equation (Z : ν → ν → ℂ) : (ν → ℂ) →ₗ[ℝ] (ν → ℂ) where
  toFun x := fun i => x i + act Z (bar x) i
  map_add' x y := by
    funext i
    simp only [act, bar, Pi.add_apply, map_add, mul_add, sum_add_distrib]
    ring
  map_smul' r x := by
    funext i
    simp only [act, bar, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      RingHom.id_apply, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring

theorem Strict.bijective {Z : ν → ν → ℂ} (hz : Strict Z) : Function.Bijective (equation Z) := by
  suffices hi : Function.Injective (equation Z) from ⟨hi, LinearMap.surjective_of_injective hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have ne : bar x ≠ 0 := by
    intro he
    apply hn
    funext i
    simpa [bar] using congrFun he i
  have he (i) : act Z (bar x) i = -x i := by
    have hh : x i + act Z (bar x) i = 0 := congrFun hx i
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh)
  have hh := hz _ ne
  simp only [he, norm_neg] at hh
  simp [bar] at hh

theorem Strict.solve {Z : ν → ν → ℂ} (hz : Strict Z) (W : ν → ℂ) :
    ∃! v : ν → ℂ, ∀ i, W i = v i + act Z (bar v) i := by
  obtain ⟨v, hv⟩ := hz.bijective.surjective W
  exact ⟨v, fun i => congrFun hv.symm i, fun u hu =>
    hz.bijective.injective ((funext hu).symm.trans hv.symm)⟩

def solution (Z : ν → ν → ℂ) (hz : Strict Z) (W : ν → ℂ) := (hz.solve W).exists.choose

theorem solution_spec (Z : ν → ν → ℂ) (hz : Strict Z) (W : ν → ℂ) (i : ν) :
    W i = solution Z hz W i + act Z (bar (solution Z hz W)) i :=
  (hz.solve W).exists.choose_spec i

def Q (Z : ν → ν → ℂ) (hz : Strict Z) (W : ν → ℂ) := cost (solution Z hz W) W

theorem Q_nonneg (Z : ν → ν → ℂ) (hz : Strict Z) (W : ν → ℂ) : 0 ≤ Q Z hz W := by
  let v := solution Z hz W
  have h := hz.positive (bar v)
  rw [show bar (bar v) = v by funext i; simp [bar]] at h
  change 0 ≤ dot (bar v) W
  have hw : W = fun i => v i + act Z (bar v) i := funext (solution_spec Z hz W)
  rw [hw]
  simpa [dot, mul_add, sum_add_distrib] using h
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Q_nonneg
