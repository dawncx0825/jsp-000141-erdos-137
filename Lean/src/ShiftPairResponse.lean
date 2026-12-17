import ShiftPair
import ShiftResponse

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section
variable {M : ℕ} {a X A B K : ℝ}

def arch (a A B X : ℝ) (s : Slot) (w : ℝ → ℝ) :=
  ∫ u in a..X, w u * (carryRow s.α A B X u + s.stop A B X u) / u^2

def first (a X : ℝ) (w : ℝ → ℝ) := ∫ u in a..X, w u / u
def second (a X : ℝ) (w : ℝ → ℝ) := ∫ u in a..X, w u / u^2

theorem eval_response (s : Slot) (J : JumpTest) (ha : 0 < a) (hx : a ≤ X)
    (hb : 0 < B) (hA : B < A) (hw : ∀ u, 0 < u → |J.eval u| ≤ K) :
    Eval a X (fun u => J.eval u * s.density A B X u / u^2) (s.response J a A B X) := by
  refine ⟨?_,rfl⟩
  have hn := s.noise_int J hb hA ha hx hw
  have ho := s.osc_int J hb hA ha hx
  have hr := (Slot.residue_int J ha hx).div_const 2
  apply ((hn.add ho).add hr).congr_uIoo
  intro u _
  unfold Slot.noise
  ring

theorem eval_first (J : JumpTest) (ha : 0 < a) (hx : a ≤ X) :
    Eval a X (fun u => J.eval u / u) (first a X J.eval) := by
  refine ⟨?_,rfl⟩
  apply (J.int_weighted ha hx (continuous_id.intervalIntegrable a X)).congr_uIoo
  rw [Set.uIoo_of_le hx]
  intro u hu
  have hp := ha.trans hu.1
  change J.eval u * u / u^2 = _
  field_simp

theorem eval_second (J : JumpTest) (ha : 0 < a) (hx : a ≤ X) :
    Eval a X (fun u => J.eval u / u^2) (second a X J.eval) := by
  refine ⟨?_,rfl⟩
  simpa using J.int_weighted ha hx (intervalIntegrable_const (c:=(1:ℝ)))

theorem split_response (hM : M=1 ∨ M.Prime) (j : ↥(tags M)) (ha : 0 < a) (hx : a ≤ X)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (J : ℕ → JumpTest)
    (hw : ∀ u, 0 < u → |(J j.val).eval u| ≤ K)
    (hz : ∀ u, 0 < u → u < a → (J j.val).eval u = 0) :
    (slot hM j).response (J j.val) a A B X =
      arch a A B X (slot hM j) (J j.val).eval +
      rowPair a X M (fun i => (J i).eval) (profile M A B) j.val +
      rankMoment M A B X * first a X (J j.val).eval +
      logMoment M A B X * second a X (J j.val).eval := by
  have ht : Test a X (J j.val).eval := ⟨(J j.val).measurable,hz,⟨K,fun u hu _ => hw u hu⟩⟩
  have hf := eval_slot (w:=fun i => (J i).eval) hM j ha hx hs hb hA ht
  have hd := eval_response (slot hM j) (J j.val) ha hx hb hA hw
  have hr := (eval_first (J j.val) ha hx).mul (rankMoment M A B X)
  have hl := (eval_second (J j.val) ha hx).mul (logMoment M A B X)
  have he := (((hd.sub hl).sub hr).sub hf).val
  rw [← sub_eq_iff_eq_add,← sub_eq_iff_eq_add,← sub_eq_iff_eq_add,← he]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hx]
  intro u hu
  have hp := ha.trans_le hu.1
  unfold Slot.density
  change _ - _ - _ - _ = _
  simp only [slot]
  field_simp
  ring

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.split_response
