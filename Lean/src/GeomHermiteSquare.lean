import GeomHermiteCauchy
import Mathlib.Tactic.LinearCombination

/- Square completion for the real form associated to a complex symmetric matrix. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped ComplexConjugate
variable {ν : Type} [Fintype ν]

def dot (x y : ν → ℂ) := ∑ i, (x i * y i).re

def act (Z : ν → ν → ℂ) (y : ν → ℂ) := fun i => ∑ j, Z i j * y j

def bar (x : ν → ℂ) := fun i => conj (x i)

def cost (v W : ν → ℂ) := dot (bar v) W

def Positive (Z : ν → ν → ℂ) : Prop := ∀ d : ν → ℂ, 0 ≤ dot d (bar d) + dot d (act Z d)

theorem dot_symm (x y : ν → ℂ) : dot x y = dot y x := by
  exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem dot_act (Z : ν → ν → ℂ) (hs : ∀ i j, Z i j = Z j i) (x y : ν → ℂ) :
    dot x (act Z y) = dot y (act Z x) := by
  simp only [dot, act, mul_sum, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  congr 1
  ring

theorem dot_bar (x : ν → ℂ) : dot x (bar x) = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dot, bar, Complex.ofReal_re, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dot_sub (x y z : ν → ℂ) (s : ℝ) :
    dot (fun i => x i - s * y i) z = dot x z - s * dot y z := by
  have mulre (a : ℂ) : ((s : ℂ) * a).re = s * a.re := by simp
  simp only [dot, sub_mul, mul_assoc, Complex.sub_re, mulre,
    sum_sub_distrib, mul_sum]

private theorem dot_sub₂ (x y z : ν → ℂ) (s : ℝ) :
    dot z (fun i => x i - s * y i) = dot z x - s * dot z y := by
  rw [dot_symm, dot_sub, dot_symm x, dot_symm y]

private theorem act_sub (Z : ν → ν → ℂ) (x y : ν → ℂ) (s : ℝ) :
    act Z (fun i => x i - s * y i) = fun i => act Z x i - s * act Z y i := by
  funext i
  simp only [act, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem complete_square (Z : ν → ν → ℂ) (hs : ∀ i j, Z i j = Z j i)
    (hp : Positive Z) (v W : ν → ℂ) (hv : ∀ i, W i = v i + act Z (bar v) i)
    (x : ν → ℂ) (s : ℝ) :
    2 * s * dot x W - dot x (act Z x) ≤ s^2 * cost v W + ∑ i, ‖x i‖^2 := by
  let d := fun i => x i - s * bar v i
  have hd : bar d = fun i => bar x i - s * v i := by
    funext i
    simp [d, bar]
  have h := hp d
  rw [hd, show d = _ from (rfl : d = fun i => x i - s * bar v i),
      act_sub, dot_sub, dot_sub, dot_sub₂, dot_sub₂, dot_sub₂, dot_sub₂, dot_act Z hs (bar v) x] at h
  have eq (y) : dot y W = dot y v + dot y (act Z (bar v)) := by
    simp [dot, hv, mul_add, sum_add_distrib]
  have bar_eq : dot (bar v) (bar x) = dot x v := by
    rw [dot_symm]
    simp [dot, bar, ← map_mul]
  rw [bar_eq, dot_bar] at h
  rw [cost, eq, eq]
  linear_combination h

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.complete_square
