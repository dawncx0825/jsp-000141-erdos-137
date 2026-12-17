import ArchSym

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def stepWave (l r t : ℝ) := wave r 0 t - wave l 0 t

def stepPair (l r u v t : ℝ) :=
  multiplier t * stepWave l r t * conj (stepWave u v t)

def stepCost (l r u v : ℝ) :=
  endpoint r v - endpoint l v - (endpoint r u - endpoint l u)

theorem step_integral {l r u v : ℝ} (hl : 0 < l) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    Integrable (stepPair l r u v) ∧
    (∫ t, stepPair l r u v t) = (stepCost l r u v:ℂ) := by
  have he : stepPair l r u v = (weighted r v - weighted l v) - (weighted r u - weighted l u) := by
    funext t
    simp only [stepPair,stepWave,weighted,Pi.sub_apply,map_sub]
    ring
  have h1 := (weighted_int hr hv).sub (weighted_int hl hv)
  have h2 := (weighted_int hr hu).sub (weighted_int hl hu)
  rw [he]
  refine ⟨h1.sub h2,?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub,integral_sub (weighted_int hr hv) (weighted_int hl hv),
    integral_sub (weighted_int hr hu) (weighted_int hl hu),
    weighted_value hr hv,weighted_value hl hv,weighted_value hr hu,weighted_value hl hu]
  · simp only [stepCost,Complex.ofReal_sub]
  · exact h1
  · exact h2

/-- Endpoint integral for the reflection kernel. -/
def plusCost (l r u v : ℝ) :=
  logPart (r+v)-logPart (l+v)-logPart (r+u)+logPart (l+u)

def gapCost (l r u v : ℝ) :=
  logPart (v-l)-logPart (v-r)-logPart (u-l)+logPart (u-r)

theorem disjointCost {l r u v : ℝ} (h : l ≤ r) (h' : r ≤ u) (h'' : u ≤ v) :
    stepCost l r u v = -gapCost l r u v/4 - plusCost l r u v/4 := by
  unfold stepCost endpoint gapCost plusCost
  rw [min_eq_left (h'.trans h''),min_eq_left (h.trans (h'.trans h'')),min_eq_left h',
    min_eq_left (h.trans h'),abs_of_nonneg (sub_nonneg.mpr (h'.trans h'')),
    abs_of_nonneg (sub_nonneg.mpr (h.trans (h'.trans h''))),abs_of_nonneg (sub_nonneg.mpr h'),
    abs_of_nonneg (sub_nonneg.mpr (h.trans h'))]
  ring

theorem diagonalCost {l r : ℝ} (h : l ≤ r) :
    stepCost l r l r =
      (logPart r - logPart l - logPart (r-l) - gammaZero*(r-l))/2 -
        plusCost l r l r/4 := by
  unfold stepCost endpoint plusCost
  rw [min_self,min_self,min_eq_left h,min_eq_right h,sub_self,sub_self,abs_zero,
    abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
    show logPart 0 = 0 by simp [logPart]]
  ring

end
end Erdos137.Trace
#print axioms Erdos137.Trace.step_integral
#print axioms Erdos137.Trace.disjointCost
#print axioms Erdos137.Trace.diagonalCost
