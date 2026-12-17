import PriceOnTuple
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α : Type} [Fintype α] [DecidableEq α]
  (A : BProbe L I (prismTuple T α)) {g : Strip b}

theorem column_loss (hA : A ≤ wholeStrip T I α g) (k : α)
    {s : Jets.Slot p K} (hs : s.1 ≤ b.shifts) :
    A.cap - (A.pull (matrixAct T (diagonal (fun j => if j=k then P.eta s else 1)))).cap ≤
      g.area := by
  let a := fun j => if j=k then P.eta s else 1
  let F (j : α) := (T.F I g).pull (axis T j)
  let G (j : α) := (T.C.star (a j) (T.F I g)).pull (axis T j)
  refine (pull_loss_mono _ hA).trans ((cap_sub_le_defect ..).trans ?_)
  simp only [wholeStrip,pull_finset_sup,matrix_pull_diag]
  refine (defect_finset_sup univ F G).trans ?_
  rw [sum_eq_single k]
  · unfold F G a
    rw [ite_eq_left rfl]
    refine (defect_pull_le ..).trans ?_
    rw [defect_of_ge (T.C.star_le (T.stable_F I g) _)]
    exact (T.loss_eta I hs g).le
  · intro j _ hj
    simp [F,G,a,hj,defect]
  simp

theorem matrix_loss (hA : A ≤ wholeStrip T I α g) (M : Matrix α α P.R)
    (S : List (Jets.Slot p K)) (hs : ∀ s ∈ S, s.1 ≤ b.shifts)
    (he : M.det = (S.map P.eta).prod) :
    A.cap ≤ (A.pull (matrixAct T M)).cap + S.length * g.area := by
  induction S generalizing M with
  | nil =>
    simp only [List.map_nil,List.prod_nil] at he
    have h := cap_pull_le (matrixAct T M.adjugate) (A.pull (matrixAct T M))
    rw [← matrix_pull_mul,mul_adjugate,he,one_smul,matrix_pull_one] at h
    simpa using h
  | cons s S ih =>
    rw [List.map_cons,List.prod_cons] at he
    obtain ⟨k,U,N,_,hn,hh⟩ := column_peel P s M _ he
    have hi := ih N (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hn
    have hb := (pull_mono (matrixAct T N) hA).trans (matrix_whole T I g N)
    have h := column_loss T I _ hb k (hs s List.mem_cons_self)
    rw [← matrix_pull_mul,← hh,matrix_pull_mul] at h
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith only [hi,h,cap_pull_le (matrixAct T U) (A.pull (matrixAct T M))]
end
end Erdos137.Price
#print axioms Erdos137.Price.matrix_loss
