import PriceReadMatrix
import PriceOneCap
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β] {s : Jets.Slot p K}
  {g f : Strip b} {D : Band}
  (A : BProbe L I (prismTuple T α)) (e : β → ℕ) (R : Matrix β α P.R)

theorem slice_age (hs : s.1 ≤ b.shifts) (hj : ∀ i, 2*(e i+1) ≤ b.n) (hf : f ≤ g)
    (h : sliceRead T I s e R g ≤ A) :
    (sliceRead T I s (fun i => e i+1) R g).defect A ≤
      Fintype.card β * (g.area-f.area) + (sliceRead T I s (fun i => e i+1) R f).defect A := by
  let Q := sliceRead T I s (fun i => e i+1) R f
  let B := sliceRead T I s e R g ⊔ Q
  have h₁ : B.defect A ≤ Q.defect A := by
    unfold B;rw [defect,defect,sup_comm _ Q,sup_assoc,sup_eq_right.mpr h]
  refine (defect_triangle _ B _).trans (add_le_add ?_ h₁)
  let P₁ i := (T.jet I s (e i+1) g).pull (axis T i)
  let P₂ i := (T.jet I s (e i) g).pull (axis T i) ⊔ (T.jet I s (e i+1) f).pull (axis T i)
  refine le_trans ?_ ((defect_pull_le (matrixAct T R) (univ.sup P₁) (univ.sup P₂)).trans
    ((defect_finset_sup univ P₁ P₂).trans ?_))
  · refine defect_mono le_rfl ?_
    rw [pull_finset_sup]
    refine Finset.sup_le fun i _ => ?_
    rw [show P₂ i = _ from rfl,pull_sup]
    exact sup_le_sup (pull_mono _ (Finset.le_sup (f:=fun i =>
      (T.jet I s (e i) g).pull (axis T i)) (mem_univ i)))
      (pull_mono _ (Finset.le_sup (f:=fun i =>
      (T.jet I s (e i+1) f).pull (axis T i)) (mem_univ i)))
  · refine (sum_le_sum (g:=fun _ => g.area-f.area) (fun i _ => ?_)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
    unfold P₁ P₂
    rw [← pull_sup]
    exact (defect_pull_le _ _ _).trans_eq (layer_age T I hs (hj i) hf)

set_option maxHeartbeats 700000 in
theorem slice_gain [DecidableEq β] (hs : s.1 ≤ b.shifts) (hj : ∀ i, 2*(e i+1) ≤ b.n)
    (M : Matrix α α P.R) (B : Matrix β β P.R) (N : Matrix β α P.R)
    (he : ∀ i j, P.eta s^(e i+1) ∣ (R*M) i j - P.eta s^e i * (B*N) i j)
    (hb : P.ev s B.det ≠ 0) (h : sliceRead T I s e R g ≤ A)
    {lag : ℝ} (hl : 0 ≤ lag) (hg : g.High D (P.w s B.det + lag))
    (hA : Saturated T I A M (g.tilt lag)) :
    (sliceRead T I s (fun i => e i+1) R g).defect A ≤
      Fintype.card β * g.area - D.width * P.w s B.det := by
  have hc := hA.bound (slice_le T I (s:=s) (fun i => e i+1) R)
  rw [slice_mul] at hc
  have hr := hc.trans (cap_mono (slice_reduce T I hs e _ _ hj he))
  have hm : sliceRead T I s (fun _ => 1) (B*N) (g.tilt lag) =
      (sheet T I s (fun _ => 1) B (g.tilt lag)).pull (matrixAct T N) :=
    matrix_pull_mul ..
  rw [hm] at hr
  have hz := hr.trans ((cap_pull_le ..).trans (sheet_upper T I hs B hb (hg.tilt hl)))
  linarith only [hz,slice_age T I A e R hs hj (g.tilt_le lag) h]

end
end Erdos137.Price
#print axioms Erdos137.Price.slice_gain
