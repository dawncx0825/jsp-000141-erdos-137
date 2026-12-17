import PriceDepthSat
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β] {s : Jets.Slot p K}
  {g : Strip b} {d : ℕ}

theorem row_perturb (hs : s.1 ≤ b.shifts) (hj : 2*d ≤ b.n)
    (r e : α → P.R) (he : ∀ j, P.eta s^d ∣ r j-e j) :
    (T.jet I s d g).pull (word T (axis T) r) ≤ (T.jet I s d g).pull (word T (axis T) e) := by
  let Q := T.jet I s d g
  let a := fun j => r j - e j
  have hx : Q.pull (word T (axis T) a) ≤ ⊥ := by
    unfold word
    generalize (univ : Finset α) = S
    induction S using Finset.induction_on with
    | empty => rw [sum_empty,pull_zero]
    | @insert i S hi ih =>
      rw [sum_insert hi]
      refine (pull_add_le Q _ _).trans (sup_le ?_ ih)
      have h := T.C.kill_dvd (jet_kill T I hs hj g) (he i)
      rw [show Q.pull (term T (a i) (axis T i)) = (T.C.star (a i) Q).pull (axis T i) from
        (pull_pull Q (T.C.act (a i)) _).symm,show Q = _ from rfl,show a i = _ from rfl,h,pull_bot]
  refine (pull_congr Q ?_).trans_le ((pull_add_le Q (word T (axis T) e)
    (word T (axis T) a)).trans (sup_le le_rfl (hx.trans bot_le)))
  filter_upwards [eventually_all.mpr (fun j => T.C.add (e j) (a j))] with i hi x
  have hh (j) : T.C.rep (r j) i = T.C.rep (e j) i + T.C.rep (a j) i := by
    rw [← hi,show e j + a j = r j by unfold a;ring]
  simp only [word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,Pi.add_apply,
    AddMonoidHom.add_apply,AddMonoidHom.comp_apply,Coeff.act_apply,hh,add_mul,sum_add_distrib]

def sliceRead (s : Jets.Slot p K) (d : β → ℕ) (R : Matrix β α P.R) (g : Strip b) :=
  (univ.sup fun i => (T.jet I s (d i) g).pull (axis T i)).pull (matrixAct T R)

theorem slice_mul (d : β → ℕ) (R : Matrix β α P.R) (M : Matrix α α P.R) :
    (sliceRead T I s d R g).pull (matrixAct T M) = sliceRead T I s d (R*M) g :=
  (matrix_pull_mul ..).symm

theorem slice_le (d : β → ℕ) (R : Matrix β α P.R) :
    sliceRead T I s d R g ≤ wholeStrip T I α g :=
  (pull_mono _ (Finset.sup_mono_fun fun i _ => pull_mono _ (T.jet_le I s (d i) g))).trans
    (matrix_whole T I g R)

theorem slice_reduce [DecidableEq β] (hs : s.1 ≤ b.shifts)
    (e : β → ℕ) (R F : Matrix β α P.R) (hj : ∀ i, 2*(e i+1) ≤ b.n)
    (he : ∀ i j, P.eta s^(e i+1) ∣ R i j - P.eta s^e i * F i j) :
    sliceRead T I s (fun i => e i+1) R g ≤ sliceRead T I s (fun _ => 1) F g := by
  let D := diagonal (fun i => P.eta s ^ e i)
  refine le_trans (b:=sliceRead T I s (fun i => e i+1) (D*F) g) ?_ ?_
  · rw [sliceRead,sliceRead,pull_finset_sup,pull_finset_sup]
    refine Finset.sup_mono_fun fun i _ => ?_
    rw [pull_pull,pull_pull]
    exact row_perturb T I hs (hj i) (R i) ((D*F) i)
      (fun j => by rw [show D = _ from rfl,diagonal_mul]; exact he i j)
  · rw [sliceRead,sliceRead,matrix_pull_mul,pull_finset_sup]
    refine pull_mono _ (Finset.sup_mono_fun fun i _ => ?_)
    rw [show D = _ from rfl,matrix_pull_diag,jet_top T I s (by have := hj i;omega)]

end
end Erdos137.Price
#print axioms Erdos137.Price.slice_reduce
