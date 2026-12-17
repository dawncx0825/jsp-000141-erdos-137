import GeomHermiteQ
import Mathlib.LinearAlgebra.Matrix.ToLin

/- Auxiliary vector identities for the Siegel disk transform of S §A4. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

abbrev Vec (I : Type) := I → ℂ
abbrev Mat (I : Type) := I → I → ℂ
abbrev Op (I : Type) := Vec I →ₗ[ℂ] Vec I

def energy (x : Vec I) := dot x (bar x)
def flip (M : Mat I) : Mat I := fun i j => conj (M i j)
def Sym (M : Mat I) := ∀ i j, M i j = M j i

omit [Fintype I] in
@[simp] theorem bar_bar (x : Vec I) : bar (bar x) = x := by ext; simp [bar]
omit [Fintype I] in
@[simp] theorem bar_zero : bar (0 : Vec I) = 0 := by ext; simp [bar]
omit [Fintype I] in
@[simp] theorem bar_add (x y : Vec I) : bar (x + y) = bar x + bar y := by ext; simp [bar]
omit [Fintype I] in
@[simp] theorem bar_sub (x y : Vec I) : bar (x - y) = bar x - bar y := by ext; simp [bar]

@[simp] theorem dot_add_l (x y z : Vec I) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]
@[simp] theorem dot_add_r (x y z : Vec I) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]
@[simp] theorem dot_sub_l (x y z : Vec I) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, sum_sub_distrib]
@[simp] theorem dot_sub_r (x y z : Vec I) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, sum_sub_distrib]
@[simp] theorem dot_bars (x y : Vec I) : dot (bar x) (bar y) = dot x y := by
  simp [dot, bar, ← map_mul]

theorem bar_dot (x y : Vec I) : dot (bar x) y = dot x (bar y) := by
  simpa using dot_bars x (bar y)

theorem energy_neg (x : Vec I) : energy (-x) = energy x := by simp [energy, dot_bar]
@[simp] theorem energy_bar (x : Vec I) : energy (bar x) = energy x := by simp only [energy,dot_bars]
@[simp] theorem energy_zero : energy (0 : Vec I) = 0 := by simp [energy,dot]
theorem energy_nonneg (x : Vec I) : 0 ≤ energy x := by
  rw [energy, dot_bar]
  exact sum_nonneg fun _ _ => sq_nonneg _

def run (M : Mat I) : Op I := Matrix.mulVecLin (M : Matrix I I ℂ)

theorem run_act (M : Mat I) (x : Vec I) : run M x = act M x := rfl

theorem run_sym {M : Mat I} (h : Sym M) (x y : Vec I) :
    dot x (run M y) = dot (run M x) y :=
  (dot_act M h x y).trans (dot_symm _ _)

theorem run_flip (M : Mat I) (x : Vec I) : run (flip M) x = bar (run M (bar x)) := by
  funext i
  simp [run_act, act, bar, flip]

omit [Fintype I] in
theorem flip_sym {M : Mat I} (h : Sym M) : Sym (flip M) :=
  fun i j => congrArg _ (h i j)

theorem contract {M : Mat I} (h : Strict M) (x : Vec I) (hx : x ≠ 0) :
    energy (run M x) < energy x := by
  rw [energy, energy, dot_bar, dot_bar, run_act]
  exact h x hx

theorem sym_of_dot {M : Mat I} (h : ∀ x y, dot x (run M y) = dot (run M x) y) : Sym M := by
  classical
  intro i j
  have aux (a : ℂ) : (a * M i j).re = (M j i * a).re := by
    have he := h (Pi.single i a) (Pi.single j 1)
    simpa [run_act, act, dot, Pi.single_apply, mul_ite, ite_mul, apply_ite Complex.re] using he
  apply Complex.ext
  · simpa using aux 1
  · simpa using aux Complex.I


def asMat (f : Op I) : Mat I := by
  classical
  exact LinearMap.toMatrix' f

theorem run_mat (f : Op I) : run (asMat f) = f := by
  classical
  exact Matrix.toLin'_toMatrix' f

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.sym_of_dot
