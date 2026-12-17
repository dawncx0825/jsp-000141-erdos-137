import PriceStripTuple
import PriceLayerRows
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {g : Strip b} {D : Band}
  {α : Type} [Fintype α] [DecidableEq α]

theorem sheet_defect (hs : s.1 ≤ b.shifts) (hg : g.On D) (M N : Matrix α α P.R)
    (hm : P.ev s M.det ≠ 0) :
    (sheet T I s (fun _ => 1) N g).defect (sheet T I s (fun _ => 1) (M*N) g) ≤
      D.width * P.w s M.det := by
  let Q := T.jet I s 1 g
  let A := sheet T I s (fun _ => 1) M g
  have hc (i) : Q.pull (word T (axis T) (M i)) ≤ A := by
    unfold A sheet
    rw [pull_finset_sup]
    refine Finset.le_sup_of_le (mem_univ i) ?_
    rw [pull_pull]
    exact le_rfl
  have h := layer_rows T I A hs (j:=0) (by have := b.big;omega) hg (axis T) M hm
    (fun _ => by simp [T.jet_zero I hs]) hc
  rw [← sheet_mul]
  exact (defect_pull_le (matrixAct T N) _ A).trans h

theorem sheet_scalar (hs : s.1 ≤ b.shifts) (a : P.R) (ha : P.ev s a ≠ 0)
    (hg : g.High D (P.w s a)) :
    (sheet T I s (fun _ => 1) (a • (1 : Matrix α α P.R)) g).cap ≤
      Fintype.card α * (g.area - D.width * P.w s a) := by
  have he : a • (1 : Matrix α α P.R) = diagonal (fun _ => a) := by
    ext i j;by_cases h : i=j <;> simp [h]
  rw [sheet,he,pull_finset_sup]
  refine (cap_finset_sup_le ..).trans ?_
  have ht := Strip.area_sub_tilt_eq hg (P.w_nonneg s a)
  rw [← show (∑ _ : α, (g.area - D.width * P.w s a)) =
    Fintype.card α * (g.area - D.width * P.w s a) by simp [mul_sub]]
  refine sum_le_sum fun i _ => ?_
  rw [matrix_pull_diag,T.one_scalar I hs ha]
  refine (cap_pull_le ..).trans_eq ?_
  rw [T.cap_one I hs]
  linarith only [ht]

theorem sheet_upper (hs : s.1 ≤ b.shifts) (M : Matrix α α P.R) (hm : P.ev s M.det ≠ 0)
    (hg : g.High D (P.w s M.det)) :
    (sheet T I s (fun _ => 1) M g).cap ≤
      Fintype.card α * g.area - D.width * P.w s M.det := by
  cases isEmpty_or_nonempty α with
  | inl h => simp [sheet,Matrix.det_isEmpty,Prism.w]
  | inr h =>
    have he : P.ev s M.adjugate.det ≠ 0 := by rw [det_adjugate,map_pow];exact pow_ne_zero _ hm
    have hu := sheet_defect T I hs hg.1 M.adjugate M he
    rw [adjugate_mul,det_adjugate,P.w_pow,
      Nat.cast_sub (Fintype.card_pos_iff.mpr h),Nat.cast_one] at hu
    have hc := (cap_sub_le_defect ..).trans hu
    linarith only [hc,sheet_scalar T I (α:=α) hs _ hm hg]

end
end Erdos137.Price
#print axioms Erdos137.Price.sheet_upper
