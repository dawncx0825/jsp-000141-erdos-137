import ShiftRam
import ShiftCombine
import ShiftBernWeak

namespace Erdos137.Shift
open Real Finset MeasureTheory Filter
open scoped Topology ArithmeticFunction
noncomputable section

def sawDelta (a A B X u : ℝ) :=
  sawCut A (1-a) X u - sawCut B (1-a) X u - sawCut (A-B) 0 X u

theorem WeakNull.sub {f g : ℝ → ℝ → ℝ} {C D : ℝ} (hf : WeakNull f C) (hg : WeakNull g D) :
    WeakNull (fun X u => f X u - g X u) (C+D) := by
  constructor
  · exact add_nonneg hf.nonneg hg.nonneg
  · intro X hx a b ha hab
    exact (hf.int X hx a b ha hab).sub (hg.int X hx a b ha hab)
  · intro X hx a b ha hab
    rw [intervalIntegral.integral_sub (hf.int X hx a b ha hab) (hg.int X hx a b ha hab)]
    exact (norm_sub_le ..).trans (add_le_add (hf.bound X hx a b ha hab) (hg.bound X hx a b ha hab))
  · intro a b ha hab
    have h := (hf.limit a b ha hab).sub (hg.limit a b ha hab)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
    exact (intervalIntegral.integral_sub (hf.int X hx a b ha hab) (hg.int X hx a b ha hab)).symm

theorem sawDelta_weak {A B : ℝ} (hB : 0 < B) (hA : B < A) (a : ℝ) :
    WeakNull (fun X u => sawDelta a A B X u - delta a A B u tilt)
      (2*sawBound A + 2*sawBound B + 2*sawBound (A-B)) := by
  have h := ((sawWeak (hB.trans hA) (1-a)).sub (sawWeak hB (1-a))).sub
    (sawWeak (sub_pos.mpr hA) 0)
  convert h using 1
  funext X u
  simp only [sawDelta,delta,tilt,sub_self]
  ring

theorem JumpTest.sawDelta_limit (J : JumpTest) {A B b : ℝ} (hB : 0 < B) (hA : B < A)
    (a : ℝ) (hb : 0 < b) :
    Tendsto (fun X => ∫ u in b..X, J.eval u * (sawDelta a A B X u - delta a A B u tilt) / u^2)
      atTop (𝓝 0) := J.weighted_limit (sawDelta_weak hB hA a) hb

def rawUpper (a A B X u : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊X/u⌋₊, Λ n / n * (carry (Int.fract (n*(1-a))) A B (n*u):ℝ)

theorem rawUpper_eq (a A B X u : ℝ) :
    rawUpper a A B X u = mangoldtSum (X/u)/2 - sawDelta a A B X u := by
  unfold rawUpper mangoldtSum sawDelta sawCut
  simp_rw [prime_saw]
  rw [sum_div,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

def ordinaryUpper (A B X u : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊X/u⌋₊, Λ n / n * (carry 0 A B (n*u):ℝ)

theorem ordinaryUpper_eq (A B X u : ℝ) :
    ordinaryUpper A B X u = mangoldtSum (X/u)/2 - sawDelta 1 A B X u := by
  rw [← rawUpper_eq]
  simp [rawUpper,ordinaryUpper]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.JumpTest.sawDelta_limit
#print axioms Erdos137.Shift.rawUpper_eq
