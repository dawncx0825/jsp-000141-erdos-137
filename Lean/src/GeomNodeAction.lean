import GeomNodeRotation

/- Exact phase correction for one node. The complex expression
   uses no conjugates of the incoming signal or matrix. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
variable {I : Type} [Fintype I]

theorem strict_zero : Strict (0 : Mat I) := by
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  simpa [act] using sum_pos' (s := univ) (fun j _ => sq_nonneg ‖x j‖)
    ⟨i, mem_univ _, by positivity⟩

@[simp] theorem run_zero (x : Vec I) : run 0 x = 0 := by
  funext i
  simp [run_act, act]

structure State (I : Type) [Fintype I] where
  W : Vec I
  Z : Mat I
  hz : Strict Z
  hs : Sym Z

namespace State
def value (p : State I) := Q p.Z p.hz p.W
def start (W : Vec I) : State I := ⟨W,0,strict_zero,fun _ _ => rfl⟩

@[simp] theorem value_start (W : Vec I) : (start W).value = energy W := by
  exact (Q_eq strict_zero (show W = W + run 0 (bar W) by simp)).trans (dot_symm ..)

def spin (p : State I) (d : Vec I) (hd : ∀ i, ‖d i‖ ≤ 1) : State I :=
  ⟨phase d p.W, rotate d p.Z, rotate_strict d hd p.hz, rotate_sym d p.hs⟩

theorem value_spin (p : State I) (d : Vec I) (hd : ∀ i, ‖d i‖ = 1) :
    (p.spin d (fun i => (hd i).le)).value = p.value := rotate_Q d hd p.hz p.W

theorem spin_zero (p : State I) (hd : ∀ i, ‖(0 : Vec I) i‖ ≤ 1) :
    p.spin 0 hd = start 0 := by
  have h₁ : phase 0 p.W = 0 := by funext i; simp [phase]
  have h₂ : rotate 0 p.Z = 0 := by funext i j; simp [rotate]
  simp [spin, start, h₁, h₂]
end State

def pairing (x y : Vec I) := ∑ i, x i * y i
@[simp] theorem pairing_re (x y : Vec I) : (pairing x y).re = dot x y := Complex.re_sum ..

namespace Node

variable (N : Node I)

def shifted (p : State I) (h : Vec I) := p.W + h + run p.Z (bar h)
def update (p : State I) (h : Vec I) : State I :=
  ⟨N.transformed p.hz (shifted p h), N.squeeze p.hz, N.squeeze_strict p.hz, N.squeeze_sym p.hz p.hs⟩

def amplitude (p : State I) (h : Vec I) : ℂ :=
  pairing (bar h) (p.W+p.W+h+run p.Z (bar h)) -
    pairing (shifted p h) (run N.C (N.solveJ p.hz (shifted p h)))

def localCost (h : Vec I) := energy h - dot h (run N.C h)

theorem update_value (p : State I) (h : Vec I) :
    (N.update p h).value = p.value + (N.amplitude p h).re := by
  change Q (N.squeeze p.hz) (N.squeeze_strict p.hz) (N.transformed p.hz (shifted p h)) = _
  rw [N.change p.hz p.hs, shifted, translate p.hz p.hs]
  simp only [State.value, amplitude, shifted, Complex.sub_re, pairing_re]
  ring

theorem amplitude_zero (h : Vec I) :
    (N.amplitude (.start 0) h).re = N.localCost h := by
  have he : N.solveJ strict_zero h = h := by
    have hh : N.J 0 h = h := by simp [J_apply]
    exact (congrArg (N.solveJ strict_zero) hh.symm).trans (inv_apply _ _ _)
  simp only [amplitude, shifted, State.start, run_zero, zero_add, add_zero, he, Complex.sub_re,
    pairing_re, localCost, energy, dot_symm (bar h) h]

end Node
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.update_value
#print axioms Erdos137.Relative.Hermite.Node.amplitude_zero
