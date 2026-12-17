import ShiftResponse
import ShiftBernCarry

namespace Erdos137.Shift
open Real MeasureTheory Filter Topology
noncomputable section

def Balanced (f : ℝ → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Integrable w ∧ Tendsto (fun X => f X - test w (log X)) atTop (𝓝 0)

namespace Balanced
variable {f g : ℝ → ℝ}

theorem of_tendsto (h : Tendsto f atTop (𝓝 0)) : Balanced f := by
  refine ⟨fun _ => 0,integrable_zero _ _ _,?_⟩
  simpa [test] using h

theorem add (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun X => f X + g X) := by
  obtain ⟨w,hw,ht⟩ := hf
  obtain ⟨z,hz,hu⟩ := hg
  refine ⟨fun u => w u + z u,hw.add hz,?_⟩
  have h := ht.add hu
  rw [add_zero] at h
  refine h.congr fun X => ?_
  simp only [test,add_mul]
  rw [integral_add (test_integrable hw _) (test_integrable hz _)]
  ring

theorem mul (hf : Balanced f) (c : ℝ) : Balanced (fun X => c*f X) := by
  obtain ⟨w,hw,ht⟩ := hf
  refine ⟨fun u => c*w u,hw.const_mul c,?_⟩
  have h := ht.const_mul c
  rw [mul_zero] at h
  refine h.congr fun X => ?_
  simp only [test,mul_assoc,integral_const_mul,mul_sub]

theorem sum {ι : Type*} (s : Finset ι) (q : ι → ℝ → ℝ) (h : ∀ i ∈ s, Balanced (q i)) :
    Balanced (fun X => ∑ i ∈ s, q i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (of_tendsto (tendsto_const_nhds (x:=(0:ℝ))))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem small (hf : Balanced f) {ε : ℝ} (he : 0 < ε) : ∃ᶠ X in atTop, f X ≤ ε := by
  obtain ⟨w,hw,ht⟩ := hf
  have h := (test_frequently hw (half_pos he)).and_eventually (ht.eventually (gt_mem_nhds (half_pos he)))
  refine h.mono fun X hx => ?_
  have hh : f X - test w (log X) < ε/2 := hx.2
  linarith [hx.1]

end Balanced

theorem Slot.balanced (s : Slot) (J : JumpTest) {A B a K : ℝ}
    (hb : 0 < B) (ha : B < A) (hl : 0 < a) (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    Balanced (s.response J a A B) := by
  refine ⟨fun u => J.weight a u / 2,(J.weight_int hl hj).div_const _,?_⟩
  refine (s.response_limit J hb ha hl hj).congr fun X => ?_
  simp only [test,div_mul_eq_mul_div,integral_div]

theorem Slot.balanced_carry (s : Slot) {A B a P Q θ : ℝ}
    (hb : 0 < B) (ha : B < A) (hl : 0 < a)
    (hq : 0 < Q) (hp : Q < P) (ht : 0 ≤ θ) (ht' : θ < 1) :
    Balanced (s.response (JumpTest.carryTest hq hp ht ht') a A B) := by
  refine s.balanced _ hb ha hl (K:=1) ?_
  intro u hu
  rw [JumpTest.carryTest_eval _ _ _ _ hu.le]
  rcases binary θ P Q u with h|h <;> simp [h]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.balanced
#print axioms Erdos137.Shift.Slot.balanced_carry
#print axioms Erdos137.Shift.Balanced.sum
#print axioms Erdos137.Shift.Balanced.small
