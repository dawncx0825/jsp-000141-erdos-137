import PriceDepthBook
import PriceStripTuple
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (s : β → Jets.Slot p K) (d : β → α → ℕ) (R : β → Matrix α α P.R)

def deck (g : Strip b) := univ.sup fun l => sheet T I (s l) (d l) (R l) g

omit [DecidableEq α] [DecidableEq β] in
theorem deck_le (g : Strip b) : deck T I s d R g ≤ wholeStrip T I α g :=
  Finset.sup_le fun l _ => sheet_le T I (d l) (R l) g

omit [DecidableEq α] [DecidableEq β] in
theorem deck_mono : Monotone (deck T I s d R) :=
  fun _ _ h => Finset.sup_mono_fun fun l _ => sheet_mono T I (d l) (R l) h

set_option maxHeartbeats 650000 in
theorem deck_step (t : β) (i : α) (J : Matrix α α P.R) (S : β → Matrix α α P.R)
    (hi : 0 < d t i) (hj : d t i ≤ b.n)
    (he : R t * J = cutAxis P (s t) i * S t)
    (hl : ∀ l, l ≠ t → S l = R l * J) (g : Strip b) :
    (deck T I s d R g).pull (matrixAct T J) = deck T I s (dropDepth d t i) S g := by
  rw [deck,pull_finset_sup,deck]
  refine Finset.sup_congr rfl fun l _ => ?_
  rw [sheet_mul]
  by_cases ht : l=t
  · subst l
    rw [he,sheet,sheet,matrix_pull_mul,pull_finset_sup]
    apply congrArg (fun A : BProbe L I (prismTuple T α) => A.pull (matrixAct T (S t)))
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [cutAxis,matrix_pull_diag]
    by_cases he' : j=i
    · subst j
      rw [ite_eq_left rfl,dropDepth,ite_eq_left ⟨rfl,rfl⟩,
        show T.C.star (P.eta (s t)) (T.jet I (s t) (d t i) g) =
          T.jet I (s t) (d t i-1) g by
            simpa only [Nat.sub_add_cancel hi] using
              (jet_cancel T I (s t) (j:=d t i - 1) (by omega) g)]
    simp [he',dropDepth]
  rw [hl _ ht,show dropDepth d t i l = d l by funext j;simp [dropDepth,ht]]

omit [DecidableEq β] in
theorem deck_pivot (t : β) (i k : α) (U : Matrix α α P.R)
    (hi : 0 < d t i) (hj : 2*d t i ≤ b.n) (hs : (s t).1 ≤ b.shifts)
    (hu : U.det = 1) (hk : P.ev (s t) (R t i k) ≠ 0)
    (he : ∀ j, P.ev (s t) ((R t*U) i j) = if j=k then P.ev (s t) (R t i k) else 0)
    (g : Strip b) :
    Saturated T I (deck T I s d R g) (U * cutAxis P (s t) k)
      (g.tilt (P.w (s t) (R t i k))) := by
  refine Saturated.comp (Saturated.unit hu) le_rfl (deck_le T I s d R g)
    (g.tilt_le _) (Saturated.diag k hs ?_)
  rw [deck,pull_finset_sup]
  refine Finset.le_sup_of_le (mem_univ t) ?_
  rw [sheet_mul]
  have hk' : P.ev (s t) ((R t * U) i k) = P.ev (s t) (R t i k) := by simp [he]
  rw [show P.w (s t) (R t i k) = P.w (s t) ((R t * U) i k) by simp [Prism.w,hk']]
  exact axis_le T I hs (d t) (R t*U) i k hi hj (hk'.symm ▸ hk)
    (fun j hj => by simp [he,hj]) g
end
end Erdos137.Price
#print axioms Erdos137.Price.deck_pivot
