import ShiftUnit
import ShiftJumpOps

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair
noncomputable section

variable {M X : ℕ} (hm : M.Prime) (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ)

def extensionTest (j : ℕ) :=
  JumpTest.sum univ (fun z => JumpTest.scale (f z) (unitTest hm h z j))

theorem extension_eval {j : ℕ} (hj : j ∈ tags M) {u : ℝ} (hu : 0 ≤ u) :
    (extensionTest hm h f j).eval u = prescribe h f j u := by
  simp only [extensionTest,JumpTest.sum_eval,JumpTest.scale_eval,unitTest_eval hm h _ hj hu,prescribe]

lemma extension_bound (j : ℕ) (hj : j ∈ tags M) (u : ℝ) (hu : 0 < u) :
    |(extensionTest hm h f j).eval u| ≤ ∑ z, (f z:ℝ) := by
  simp only [extensionTest,JumpTest.sum_eval,JumpTest.scale_eval]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (unitTest_bound hm h z hj hu)

def extensionProbe : Probe M where
  J := extensionTest hm h f
  bound j hj := ⟨_,extension_bound hm h f j hj⟩
  zero j hj u hu hh := by
    simp only [extensionTest,JumpTest.sum_eval,JumpTest.scale_eval,
      unitTest_zero hm h _ hj hu hh,mul_zero,sum_const_zero]

theorem extension_agrees (hx : (X:ℝ) < M-1) (i : (ZMod M)ˣ) {u Y : ℝ}
    (hu : 0 ≤ u) (hy : u < Y) :
    ((extensionProbe hm h f).J (tag hm i).val).eval u =
      ((orbit hm hx h).extend Y f (i,u):ℝ) := by
  rw [prescribe_eq,ite_eq_left hy]
  exact extension_eval hm h f (tag hm i).property hu

theorem extension_bill (h' : (ZMod M)ˣ) (g : Bool × Cell X → ℕ) :
    Balanced (bill hm h f (extensionProbe hm h' g)) :=
  bill_balanced hm h f _

theorem signed_bills {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (r : ι → (ZMod M)ˣ) (q : ι → Bool × Cell X → ℕ) (T : ι → Probe M) :
    Balanced (fun Y => ∑ i ∈ s, c i * bill hm (r i) (q i) (T i) Y) :=
  Balanced.sum s _ (fun i _ => (bill_balanced hm (r i) (q i) (T i)).mul (c i))

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.extension_agrees
#print axioms Erdos137.Shift.Band.extension_bill
#print axioms Erdos137.Shift.Band.signed_bills
