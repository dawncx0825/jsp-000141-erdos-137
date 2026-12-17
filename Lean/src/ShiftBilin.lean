import ShiftPairMoments
import ShiftJumpOps

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section

abbrev Rows := ℕ → JumpTest

def vals (F : Rows) (j : ℕ) := (F j).eval

def mirror (M j : ℕ) := if M=1 then j else M-j

def kernel (a X : ℝ) (K : ℝ → ℝ → ℝ) (J T : JumpTest) :=
  J.ends a X (fun x => T.ends a X (K x))

def archForm (M : ℕ) (a X : ℝ) (F G : Rows) :=
  ∑ j ∈ tags M, (kernel a X sameEnd (F j) (G j) +
    kernel a X oppEnd (F (mirror M j)) (G j))

def momentsForm (M : ℕ) (a X : ℝ) (F G : Rows) :=
  (rankSum a X M (vals F) * logSum a X M (vals G) +
    logSum a X M (vals F) * rankSum a X M (vals G)) / (tags M).card

def bilin (M : ℕ) (a X : ℝ) (F G : Rows) :=
  archForm M a X F G + polarized a X M (vals G) (vals F) + momentsForm M a X F G

def W (M : ℕ) (a X : ℝ) (F : Rows) := bilin M a X F F / (2*(tags M).card)

theorem kernel_comm (a X : ℝ) (K : ℝ → ℝ → ℝ) (h : ∀ x y, K x y = K y x)
    (J T : JumpTest) : kernel a X K J T = kernel a X K T J := by
  unfold kernel JumpTest.ends
  simp only [← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h (max a (J.pos j))⁻¹ (max a (T.pos i))⁻¹,h (max a (J.pos j))⁻¹ X⁻¹,
    h X⁻¹ (max a (T.pos i))⁻¹]
  ring

theorem same_comm (a X : ℝ) (J T : JumpTest) :
    kernel a X sameEnd J T = kernel a X sameEnd T J := by
  apply kernel_comm
  intro x y
  unfold sameEnd
  rw [min_comm,abs_sub_comm]
  ring

theorem opp_comm (a X : ℝ) (J T : JumpTest) :
    kernel a X oppEnd J T = kernel a X oppEnd T J := by
  apply kernel_comm
  intro x y
  unfold oppEnd
  rw [add_comm,add_comm x]

theorem mirror_mem {M j : ℕ} (hj : j ∈ tags M) : mirror M j ∈ tags M := by
  by_cases h : M=1
  · simpa [mirror,h] using hj
  · simp [mirror,tags,h] at *; omega

theorem mirror_mirror {M j : ℕ} (hj : j ∈ tags M) : mirror M (mirror M j) = j := by
  by_cases h : M=1
  · simp [mirror,h]
  · simp [mirror,tags,h] at *; omega

theorem archForm_comm (M : ℕ) (a X : ℝ) (F G : Rows) :
    archForm M a X F G = archForm M a X G F := by
  rw [archForm,archForm,sum_add_distrib,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => same_comm a X (F j) (G j)
  · refine sum_bij (fun j _ => mirror M j) (fun _ hj => mirror_mem hj) ?_ ?_ ?_
    · intro i hi j hj he
      rw [← mirror_mirror hi,← mirror_mirror hj,he]
    · exact fun j hj => ⟨_,mirror_mem hj,mirror_mirror hj⟩
    · intro j hj
      rw [mirror_mirror hj,opp_comm]

theorem bilin_comm (M : ℕ) (a X : ℝ) (F G : Rows) :
    bilin M a X F G = bilin M a X G F := by
  rw [bilin,bilin,archForm_comm,polarized_comm]
  unfold momentsForm
  ring

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.bilin_comm
