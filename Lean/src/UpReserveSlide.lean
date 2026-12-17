import UpTensorChoose

namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {L a : ℕ} [NeZero L] {B τ : ℝ}

theorem shift_sum (δ : ℕ → ℝ) (L a : ℕ) :
    ∑ i ∈ range L, (δ i - δ (i+a)) = ∑ i ∈ range a, (δ i - δ (L+i)) := by
  simp only [sum_sub_distrib, add_comm _ a]
  have h := sum_range_add δ a L
  rw [add_comm a L,sum_range_add] at h
  linarith

theorem slide_avg (ha : a ≤ L) (δ : ℕ → ℝ) (hδ : ∀ i < L+a, |δ i| ≤ B)
    (f : Fin L → ℝ) (hf : ∀ i, f i ≤ δ i - δ (i.val+a) + τ) :
    (𝔼 i, f i) ≤ 2 * a * B / L + τ := by
  have hn : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  refine (expect_le_expect (s:=univ) fun i _ => hf i).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => δ i - δ (i+a)),shift_sum]
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _
  calc
    _ ≤ ∑ _ ∈ range a, (2 * B) := by
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      linarith only [(abs_le.mp (hδ i (by omega))).2,(abs_le.mp (hδ (L+i) (by omega))).1]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.slide_avg
