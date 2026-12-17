import ShiftPairTotal
import ShiftBalanced
import ShiftArchCost

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {M : ℕ} {a X A B : ℝ}

/-- Unnormalized sum over the labels, with both orientations of the prime-power contacts. -/
def paired (hM : M=1 ∨ M.Prime) (a A B : ℝ) (J : ℕ → JumpTest) (X : ℝ) :=
  (∑ j ∈ (tags M).attach, (slot hM j).archCost (J j.val) a A B X) +
  polarized a X M (fun i => (J i).eval) (profile M A B) +
  rankMoment M A B X * logSum a X M (fun i => (J i).eval) +
  logMoment M A B X * rankSum a X M (fun i => (J i).eval)

theorem paired_eq (hM : M=1 ∨ M.Prime) (ha : 0 < a) (hx : a ≤ X)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (J : ℕ → JumpTest)
    (hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K)
    (hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0) :
    paired hM a A B J X =
      ∑ j ∈ (tags M).attach, (slot hM j).response (J j.val) a A B X := by
  exact (response_sum hM ha hx hs hb hA J hw hz
    (fun s T => s.archCost T a A B X) fun s T => (s.arch_value T hb hA ha hx).2).symm

theorem balanced_pair (hM : M=1 ∨ M.Prime) (ha : 0 < a)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (J : ℕ → JumpTest)
    (hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K)
    (hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0) :
    Balanced (paired hM a A B J) := by
  have h (j : ↥(tags M)) := hw j.val j.property
  have ht (j : ↥(tags M)) (_ : j ∈ (tags M).attach) :
      Balanced ((slot hM j).response (J j.val) a A B) := by
    obtain ⟨K,hK⟩ := h j
    exact (slot hM j).balanced _ hb hA ha hK
  obtain ⟨w,hw',hl⟩ := Balanced.sum (tags M).attach
    (fun j => (slot hM j).response (J j.val) a A B) ht
  refine ⟨w,hw',hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with X hx
  rw [paired_eq hM ha hx hs hb hA J hw hz]

structure Data where
  M : ℕ
  hM : M=1 ∨ M.Prime
  a : ℝ
  A : ℝ
  B : ℝ
  J : ℕ → JumpTest
  ha : 0 < a
  hs : M*A*a ≤ 1
  hb : 0 < B
  hA : B < A
  hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K
  hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0

def Data.cost (D : Data) := paired D.hM D.a D.A D.B D.J

theorem Data.balanced (D : Data) : Balanced D.cost :=
  balanced_pair D.hM D.ha D.hs D.hb D.hA D.J D.hw D.hz

theorem signed {ι : Type*} (s : Finset ι) (D : ι → Data) (c : ι → ℝ) :
    Balanced (fun X => ∑ i ∈ s, c i * (D i).cost X) :=
  Balanced.sum s (fun i X => c i * (D i).cost X) fun i _ => (D i).balanced.mul (c i)

theorem signed_small {ι : Type*} (s : Finset ι) (D : ι → Data) (c : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) : ∃ᶠ X in atTop, ∑ i ∈ s, c i * (D i).cost X ≤ ε :=
  (signed s D c).small he

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.balanced_pair
#print axioms Erdos137.Shift.Pair.signed_small
