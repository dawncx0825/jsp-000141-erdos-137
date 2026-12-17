import PriceColumnPeel
import PriceWord
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

abbrev prismTuple (α : Type) := fun i => α → T.X i

def axis (k : α) (i : ι) : prismTuple T α i →+ T.X i :=
  Pi.evalAddMonoidHom _ k

def matrixAct (M : Matrix β α P.R) (i : ι) : prismTuple T α i →+ prismTuple T β i :=
  AddMonoidHom.pi fun k => word T (axis T) (M k) i

def wholeStrip (α : Type) [Fintype α] (g : Strip b) :=
  univ.sup fun k : α => (T.F I g).pull (axis T k)

omit [Fintype β] in
theorem act_entry (M : Matrix β α P.R) (i : ι) (x : prismTuple T α i) (k : β) :
    matrixAct T M i x k = ∑ j, T.C.rep (M k j) i * x j := by
  change word T (axis T) (M k) i x = _
  simp only [word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,Coeff.act_apply]
  rfl

omit [Fintype α] in
theorem rep_sum (S : Finset α) (f : α → P.R) :
    ∀ᶠ i in u, T.C.rep (∑ j ∈ S, f j) i = ∑ j ∈ S, T.C.rep (f j) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using T.C.zero
  | @insert a S ha ih =>
    filter_upwards [ih,T.C.add (f a) (∑ j ∈ S, f j)] with i hi he
    rw [sum_insert ha,sum_insert ha,he,hi]

theorem matrix_pull_mul (A : BProbe L I (prismTuple T γ))
    (M : Matrix γ β P.R) (N : Matrix β α P.R) :
    A.pull (matrixAct T (M*N)) = (A.pull (matrixAct T M)).pull (matrixAct T N) := by
  rw [pull_pull]
  refine pull_congr A ?_
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr (fun j =>
    rep_sum T univ (fun t => M k t * N t j))),
    eventually_all.mpr (fun k => eventually_all.mpr (fun j =>
      eventually_all.mpr (fun t => T.C.mul (M k t) (N t j))))] with i h e x
  funext k
  rw [AddMonoidHom.comp_apply]
  simp only [act_entry,Matrix.mul_apply,h,e,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

theorem matrix_pull_diag [DecidableEq α] (Q : BProbe L I T.X) (a : α → P.R) (k : α) :
    (Q.pull (axis T k)).pull (matrixAct T (diagonal a)) = (T.C.star (a k) Q).pull (axis T k) := by
  rw [Coeff.star,pull_pull,pull_pull]
  refine pull_congr Q ?_
  filter_upwards [T.C.zero] with i hi x
  change matrixAct T (diagonal a) i x k = T.C.rep (a k) i * x k
  rw [act_entry,sum_eq_single k]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    rw [diagonal_apply_ne _ hj.symm,hi,zero_mul]
  simp

theorem matrix_pull_one [DecidableEq α] (A : BProbe L I (prismTuple T α)) :
    A.pull (matrixAct T 1) = A := by
  refine (pull_congr A ?_).trans (pull_id A)
  filter_upwards [T.C.zero,T.C.one] with i hi he x
  funext k
  change matrixAct T (1 : Matrix α α P.R) i x k = x k
  rw [act_entry,sum_eq_single k]
  · rw [one_apply_eq,he,one_mul]
  · intro j _ hj
    rw [one_apply_ne hj.symm,hi,zero_mul]
  simp

theorem matrix_whole (g : Strip b) (M : Matrix β α P.R) :
    (wholeStrip T I β g).pull (matrixAct T M) ≤ wholeStrip T I α g := by
  rw [wholeStrip,pull_finset_sup]
  refine Finset.sup_le fun k _ => ?_
  rw [pull_pull]
  exact word_le T I (axis T) (T.F I g) _ (T.stable_F I g)
    (fun i => Finset.le_sup (f:=fun i => (T.F I g).pull (axis T i)) (mem_univ i)) (M k)
end
end Erdos137.Price
#print axioms Erdos137.Price.matrix_pull_mul
