import ShiftPairResponse

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
noncomputable section
variable {M : ℕ} {a X A B : ℝ}

def logSum (a X : ℝ) (M : ℕ) (w : ℕ → ℝ → ℝ) :=
  ∑ j ∈ tags M, first a X (w j)

def rankSum (a X : ℝ) (M : ℕ) (w : ℕ → ℝ → ℝ) :=
  ∑ j ∈ tags M, second a X (w j)

theorem rowPair_sum (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) :
    (∑ j ∈ (tags M).attach, rowPair a X M w f j.val) = polarized a X M w f := by
  rw [sum_attach (tags M) (rowPair a X M w f)]
  unfold rowPair polarized
  rw [sum_sub_distrib,sum_sub_distrib,reverse]
  rfl

theorem response_sum (hM : M=1 ∨ M.Prime) (ha : 0 < a) (hx : a ≤ X)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (J : ℕ → JumpTest)
    (hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K)
    (hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0)
    (c : Slot → JumpTest → ℝ)
    (hc : ∀ (s : Slot) (T : JumpTest), arch a A B X s T.eval = c s T) :
    (∑ j ∈ (tags M).attach, (slot hM j).response (J j.val) a A B X) =
      (∑ j ∈ (tags M).attach, c (slot hM j) (J j.val)) +
      polarized a X M (fun i => (J i).eval) (profile M A B) +
      rankMoment M A B X * logSum a X M (fun i => (J i).eval) +
      logMoment M A B X * rankSum a X M (fun i => (J i).eval) := by
  rw [← rowPair_sum,logSum,rankSum,← sum_attach (tags M) (fun j => first a X (J j).eval),
    ← sum_attach (tags M) (fun j => second a X (J j).eval),mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨K,hK⟩ := hw j.val j.property
  rw [split_response hM j ha hx hs hb hA J hK (hz j.val j.property),hc]

theorem polarized_comm (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) :
    polarized a X M w f = polarized a X M f w := by
  have hs : (∑ j ∈ tags M, diagRow a X M w f j) = ∑ j ∈ tags M, diagRow a X M f w j := by
    unfold diagRow
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have he : diagonal M i j = diagonal M j i := by simp only [diagonal, eq_comm (a:=i)]
    rw [he,contact,contact]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    simp only [Nat.cast_one,div_one,mul_comm]
  rw [polarized,polarized,hs]
  ring

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.response_sum
#print axioms Erdos137.Shift.Pair.polarized_comm
