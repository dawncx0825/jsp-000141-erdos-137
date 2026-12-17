import ShiftPairArch
import ShiftBernStair

namespace Erdos137.Shift.JumpTest
open Real Finset
noncomputable section

def scale (c : ℝ) (J : JumpTest) : JumpTest where
  I := J.I
  pos := J.pos
  coeff i := c*J.coeff i
  positive := J.positive
  finite := J.finite
  small := by simpa only [abs_mul,mul_div_assoc] using J.small.mul_left |c|

@[simp] theorem scale_eval (c : ℝ) (J : JumpTest) (u : ℝ) :
    (scale c J).eval u = c*J.eval u := by
  rw [eval,eval,mul_sum]
  rfl

@[simp] theorem scale_ends (c : ℝ) (J : JumpTest) (a X : ℝ) (f : ℝ → ℝ) :
    (scale c J).ends a X f = c*J.ends a X f := by
  rw [ends,ends,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem ends_hasSum (J : JumpTest) (a X : ℝ) (f : ℝ → ℝ) :
    HasSum (fun i => if J.pos i ≤ X then
      J.coeff i * (f (max a (J.pos i))⁻¹ - f X⁻¹) else 0) (J.ends a X f) := by
  have he : J.ends a X f = ∑ i ∈ J.trunc X, if J.pos i ≤ X then
      J.coeff i * (f (max a (J.pos i))⁻¹ - f X⁻¹) else 0 :=
    sum_congr rfl fun i hi => (ite_eq_left (J.mem_trunc.mp hi)).symm
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (mt J.mem_trunc.mpr hi)

@[simp] theorem plus_ends (J T : JumpTest) (a X : ℝ) (f : ℝ → ℝ) :
    (J.plus T).ends a X f = J.ends a X f + T.ends a X f := by
  apply ((J.plus T).ends_hasSum a X f).unique
  exact HasSum.sum (J.ends_hasSum a X f) (T.ends_hasSum a X f)

variable {ι : Type*}

private theorem exists_sum (s : Finset ι) (q : ι → JumpTest) :
    ∃ J : JumpTest, (∀ t, J.eval t = ∑ i ∈ s, (q i).eval t) ∧
      ∀ a X f, J.ends a X f = ∑ i ∈ s, (q i).ends a X f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨scale 0 (ofFinite (fun _ : Unit => 1) (fun _ => 0) (fun _ => one_pos)),?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨J,hj,he⟩ := ih
    refine ⟨(q i).plus J,?_⟩
    simp [hj,he,hi]

def sum (s : Finset ι) (q : ι → JumpTest) := (exists_sum s q).choose

@[simp] theorem sum_eval (s : Finset ι) (q : ι → JumpTest) (t : ℝ) :
    (sum s q).eval t = ∑ i ∈ s, (q i).eval t :=
  (exists_sum s q).choose_spec.1 t

@[simp] theorem sum_ends (s : Finset ι) (q : ι → JumpTest) (a X : ℝ) (f : ℝ → ℝ) :
    (sum s q).ends a X f = ∑ i ∈ s, (q i).ends a X f :=
  (exists_sum s q).choose_spec.2 a X f

end
end Erdos137.Shift.JumpTest
#print axioms Erdos137.Shift.JumpTest.sum_eval
#print axioms Erdos137.Shift.JumpTest.sum_ends
