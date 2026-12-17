import GeomNodeAction
import Mathlib.Algebra.BigOperators.Expect

/- Exact separation of phases for a finite alphabet. The same
   complex scalar corrects every assignment. Arbitrary correlations
   between the input vectors are allowed at this point. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped BigOperators

variable {I X : Type} [Fintype I]

structure Step (I X : Type) [Fintype I] where
  N : Node I
  h : X → Vec I
  d : Vec I
  hd : ∀ i, ‖d i‖ ≤ 1

def Step.reset (s : Step I X) : Step I X := {s with d := 0, hd := by simp}

def Step.incoming (s : Step I X) (p : State I) := p.spin s.d s.hd
def Step.value (s : Step I X) (p : State I) (x : X) := s.N.update (s.incoming p) (s.h x)
def Step.correction (s : Step I X) (p : State I) (x : X) :=
  s.N.amplitude (s.incoming p) (s.h x) - s.N.amplitude (.start 0) (s.h x)

theorem Step.correction_reset (s : Step I X) (p : State I) (x : X) :
    s.reset.correction p x = 0 := by
  simp [correction, reset, incoming, State.spin_zero]

theorem Step.split (s : Step I X) (hd : ∀ i, ‖s.d i‖ = 1) (p : State I) (x : X) :
    (s.value p x).value = p.value + s.N.localCost (s.h x) + (s.correction p x).re := by
  have he : (s.incoming p).value = p.value := p.value_spin s.d hd
  rw [value, Node.update_value, he, correction, Complex.sub_re, Node.amplitude_zero]
  ring

namespace Chain

def result (W : X → Vec I) (x : X) : List (Step I X) → State I
  | [] => .start (W x)
  | s::ss => s.value (result W x ss) x

def bill (W : X → Vec I) (x : X) : List (Step I X) → ℝ
  | [] => energy (W x)
  | s::ss => bill W x ss + s.N.localCost (s.h x)

def remainder (W : X → Vec I) (x : X) : List (Step I X) → ℂ
  | [] => 0
  | s::ss => remainder W x ss + s.correction (result W x ss) x

variable (W : X → Vec I) (ss : List (Step I X))

theorem remainder_reset (x : X) : remainder W x (ss.map Step.reset) = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [remainder, ih, Step.correction_reset]

theorem split (hd : ∀ s ∈ ss, ∀ i, ‖s.d i‖ = 1) (x : X) :
    (result W x ss).value = bill W x ss + (remainder W x ss).re := by
  induction ss with
  | nil => simp [result, bill, remainder]
  | cons s ss ih =>
    rw [result, Step.split s (hd s (by simp)), ih (fun t ht => hd t (by simp [ht])),
        bill, remainder, Complex.add_re]
    ring

variable [Fintype X]

def compensation : ℂ := 𝔼 x, remainder W x ss

theorem compensation_reset : compensation W (ss.map Step.reset) = 0 := by
  simp [compensation, remainder_reset]

theorem average (hd : ∀ s ∈ ss, ∀ i, ‖s.d i‖ = 1) :
    (𝔼 x, (result W x ss).value) = (𝔼 x, bill W x ss) + (compensation W ss).re := by
  simp only [split W ss hd, expect_add_distrib, compensation]
  congr 1
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.re_sum]
  simp

end Chain
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Chain.average
#print axioms Erdos137.Relative.Hermite.Chain.compensation_reset
