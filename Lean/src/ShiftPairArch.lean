import ShiftFTC
import ShiftNoise

namespace Erdos137.Shift.JumpTest
open Real Set MeasureTheory Finset
noncomputable section

variable (J : JumpTest) {a X : ℝ}

def ends (a X : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ J.trunc X, J.coeff i * (f (max a (J.pos i))⁻¹ - f X⁻¹)

def PairValue (a X : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  IntervalIntegrable (fun u => J.eval u * f u / u^2) volume a X ∧
    (∫ u in a..X, J.eval u * f u / u^2) = r

lemma pairEnd {f g : ℝ → ℝ} (ha : 0 < a) (hx : a ≤ X)
    (hi : IntervalIntegrable f volume a X)
    (he : ∀ b, 0 < b → b ≤ X → (∫ u in b..X, f u/u^2) = g b⁻¹ - g X⁻¹) :
    J.PairValue a X f (J.ends a X g) := by
  refine ⟨J.int_weighted ha hx hi,?_⟩
  trans ∫ t in a..X, ∑ i ∈ J.trunc X, J.slice i f t
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact J.expand ht.2 f
  rw [intervalIntegral.integral_finsetSum fun i _ => J.slice_int i ha hx hi,ends]
  refine sum_congr rfl fun i h => ?_
  have hh := max_le hx (J.mem_trunc.mp h)
  rw [J.slice_val i hx (fun _ => f),above,ite_eq_left hh,he _ (lt_max_of_lt_left ha) hh]

variable {J} {f g : ℝ → ℝ} {x y : ℝ}

lemma PairValue.add (hf : J.PairValue a X f x) (hg : J.PairValue a X g y) :
    J.PairValue a X (fun u => f u+g u) (x+y) := by
  simp only [PairValue,mul_add,add_div]
  exact ⟨hf.1.add hg.1,by rw [intervalIntegral.integral_add hf.1 hg.1,hf.2,hg.2]⟩

lemma PairValue.sub (hf : J.PairValue a X f x) (hg : J.PairValue a X g y) :
    J.PairValue a X (fun u => f u-g u) (x-y) := by
  simp only [PairValue,mul_sub,sub_div]
  exact ⟨hf.1.sub hg.1,by rw [intervalIntegral.integral_sub hf.1 hg.1,hf.2,hg.2]⟩

lemma PairValue.scale (hf : J.PairValue a X f x) (c : ℝ) :
    J.PairValue a X (fun u => c*f u) (c*x) := by
  have he (u : ℝ) : J.eval u*(c*f u)/u^2=c*(J.eval u*f u/u^2) := by ring
  simp only [PairValue,he]
  exact ⟨hf.1.const_mul _,by rw [intervalIntegral.integral_const_mul,hf.2]⟩

lemma PairValue.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {G : ι → ℝ}
    (h : ∀ i ∈ s, J.PairValue a X (F i) (G i)) :
    J.PairValue a X (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, G i) := by
  simp only [PairValue,mul_sum,sum_div]
  exact ⟨intervalIntegrable_iff.mpr (integrable_finsetSum _ fun i hi => (h i hi).1.def'),
    by rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).1)]
       exact sum_congr rfl fun i hi => (h i hi).2⟩

end
end Erdos137.Shift.JumpTest
#print axioms Erdos137.Shift.JumpTest.pairEnd
