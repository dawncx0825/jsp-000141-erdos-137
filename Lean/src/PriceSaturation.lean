import PriceLayerAge
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α : Type} [Fintype α] [DecidableEq α]
  (A : BProbe L I (prismTuple T α)) {g f : Strip b}

def Saturated (M : Matrix α α P.R) (g : Strip b) : Prop :=
  ∀ B : BProbe L I (prismTuple T α), B ≤ wholeStrip T I α g →
    ∀ C : BProbe L I (prismTuple T α), C ≤ wholeStrip T I α g →
    B.defect (A ⊔ C) ≤ (B.pull (matrixAct T M)).defect (C.pull (matrixAct T M))

variable {T I A} {M N : Matrix α α P.R}

omit [DecidableEq α] in
theorem Saturated.comp (h : Saturated T I A M g)
    {A₀ : BProbe L I (prismTuple T α)} (ha : A₀ ≤ A) (ha' : A₀ ≤ wholeStrip T I α g)
    (hle : f ≤ g)
    (h' : Saturated T I (A₀.pull (matrixAct T M)) N f) : Saturated T I A (M*N) f := by
  intro B hB C hC
  rw [matrix_pull_mul,matrix_pull_mul]
  have h₁ : wholeStrip T I α f ≤ wholeStrip T I α g := by
    exact Finset.sup_mono_fun fun i _ => pull_mono _ (T.F_mono I hle)
  refine le_trans ?_ (h' (B.pull (matrixAct T M)) ((pull_mono _ hB).trans (matrix_whole T I f M))
    (C.pull (matrixAct T M)) ((pull_mono _ hC).trans (matrix_whole T I f M)))
  rw [← pull_sup]
  have h₂ := h B (hB.trans h₁) (A₀ ⊔ C) (sup_le ha' (hC.trans h₁))
  rwa [← sup_assoc,sup_eq_left.mpr ha] at h₂

omit [DecidableEq α] in
theorem Saturated.bound (h : Saturated T I A M g) {B : BProbe L I (prismTuple T α)}
    (hb : B ≤ wholeStrip T I α g) : B.defect A ≤ (B.pull (matrixAct T M)).cap := by
  simpa using h B hb ⊥ bot_le

theorem Saturated.unit (h : M.det = 1) : Saturated T I A M g := by
  intro B _ C _
  have hc := defect_pull_le (matrixAct T M.adjugate) (B.pull (matrixAct T M)) (C.pull (matrixAct T M))
  rw [← matrix_pull_mul,← matrix_pull_mul,mul_adjugate,h,one_smul,matrix_pull_one,matrix_pull_one] at hc
  exact (defect_mono le_rfl le_sup_right).trans hc

theorem Saturated.diag (k : α) {s : Jets.Slot p K} (hs : s.1 ≤ b.shifts)
    (h : (T.jet I s 1 g).pull (axis T k) ≤ A) :
    Saturated T I A (diagonal (fun j => if j=k then P.eta s else 1)) g := by
  intro B hB C hC
  let Q := (T.jet I s 1 g).pull (axis T k)
  have hQ : Q ≤ wholeStrip T I α g :=
    Finset.le_sup_of_le (mem_univ k) (pull_mono _ (T.jet_le I s 1 g))
  have hc : Q.cap = g.area := by
    rw [show Q = _ from rfl,cap_pull _ _ (.of_forall fun i x => ⟨fun _ => x,rfl⟩),
      T.cap_one I hs]
  let D := matrixAct T (diagonal (fun j => if j=k then P.eta s else 1))
  have hl := column_loss T I (B ⊔ (Q ⊔ C)) (sup_le hB (sup_le hQ hC)) k hs
  rw [pull_sup,pull_sup,show Q = _ from rfl,matrix_pull_diag,ite_eq_left rfl,
    show T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ by
      simpa only [pow_one] using (jet_kill T I hs (j:=1) (le_trans (by decide) b.big) g),
    pull_bot,bot_sup_eq] at hl
  refine (defect_mono le_rfl (sup_le_sup h le_rfl)).trans ?_
  rw [defect,defect]
  have hk : C.defect Q ≥ (C.pull D).cap := by
    have hn : Q.pull D = ⊥ := by
      unfold Q D
      rw [matrix_pull_diag,ite_eq_left rfl]
      simpa only [pow_one,pull_bot] using congrArg (fun R => R.pull (axis T k))
        (jet_kill T I hs (j:=1) (le_trans (by decide) b.big) g)
    simpa only [hn,defect_bot] using (defect_pull_le D C Q)
  rw [defect,hc,sup_comm C Q] at hk
  change _ ≤ _ - (C.pull D).cap
  linarith only [hl,hk]

end
end Erdos137.Price
#print axioms Erdos137.Price.Saturated.diag
