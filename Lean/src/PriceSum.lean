import PriceCommonGain

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Type} [Field E] [NumberField E]
  {p : Nat.Primes} {b : Budget p} {P : Prism p E}
  (T : Frame L P b) (I : Sector)
  {A β : Type} [Fintype A] [Finite β]
  {ι' : Type} {S : Finset ι'} (g : ι' → Strip b)
  (R : A → (β → b.alphabet E) →+ b.alphabet E)

def master (g : Strip b) :=
  univ.sup fun i => ((T.F I g).pull T.lit).pull (fun _ => R i)

theorem master_cap (hr : Function.Surjective (AddMonoidHom.pi R)) (g : Strip b) :
    (master T I R g).cap = ∑ _i : A, ((T.F I g).pull T.lit).cap := by
  let X := b.alphabet E
  let Q := (T.F I g).pull T.lit
  let J : BProbe L I (fun _ => A → X) := univ.sup fun i : A =>
    Q.pull (fun _ => Pi.evalAddMonoidHom (fun _ => X) i)
  have he : master T I R g = J.pull (fun _ => AddMonoidHom.pi R) := by
    unfold master J
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    exact (pull_pull Q (fun _ => Pi.evalAddMonoidHom (fun _ => X) i)
      (fun _ => AddMonoidHom.pi R)).symm
  rw [he,cap_pull _ _ (.of_forall fun _ => hr)]
  exact cap_tuple (fun _ : A => Q)

theorem sum_master (hr : Function.Surjective (AddMonoidHom.pi R))
    (hd : (S : Set ι').Pairwise fun i j => Disjoint (g i) (g j))
    (hs : (S.sup g).Simple) (hs' : ∀ i ∈ S, (g i).Simple) :
    (S.sup (fun i => master T I R (g i))).cap =
      ∑ i ∈ S, (master T I R (g i)).cap := by
  let C (i : ι') := T.F I (g i)
  let Q := (S.sup C).pull T.lit
  let Y := univ.sup fun j => Q.pull (fun _ => R j)
  have he : S.sup (fun i => master T I R (g i)) = Y := by
    simp only [master,Y,Q,C,pull_finset_sup]
    refine le_antisymm (Finset.sup_le fun i hi => Finset.sup_le fun j hj =>
      Finset.le_sup_of_le hj (Finset.le_sup_of_le hi le_rfl))
      (Finset.sup_le fun j hj => Finset.sup_le fun i hi =>
        Finset.le_sup_of_le hi (Finset.le_sup_of_le hj le_rfl))
  let X := b.alphabet E
  let J : BProbe L I (fun _ => A → X) := univ.sup fun i : A =>
    Q.pull (fun _ => Pi.evalAddMonoidHom (fun _ => X) i)
  have he' : Y = J.pull (fun _ => AddMonoidHom.pi R) := by
    unfold Y J
    rw [pull_finset_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    exact (pull_pull Q (fun _ => Pi.evalAddMonoidHom (fun _ => X) i)
      (fun _ => AddMonoidHom.pi R)).symm
  have hc : J.cap = ∑ _i : A, Q.cap := cap_tuple (fun _ : A => Q)
  rw [he,he',cap_pull _ _ (.of_forall fun _ => hr),hc]
  simp_rw [master_cap T I R hr]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold Q
  rw [T.cap_lit hs (T.le_F_sup g C (fun _ _ => le_rfl)),
    T.additive_split g C (fun _ _ => le_rfl) hd]
  exact sum_congr rfl fun j hj => (T.cap_lit (hs' j hj) le_rfl).symm

theorem sum_under_master (hr : Function.Surjective (AddMonoidHom.pi R))
    (hd : (S : Set ι').Pairwise fun i j => Disjoint (g i) (g j))
    (hs : (S.sup g).Simple) (hs' : ∀ i ∈ S, (g i).Simple)
    (n : ℕ) (Q : ι' → BProbe L I (fun _ => β → b.alphabet E))
    (hq : ∀ i ∈ S, Q i ≤ (master T I R (g i)).pull (scaleTuple n)) :
    (S.sup Q).cap = ∑ i ∈ S, (Q i).cap := by
  refine additive_down (sum_master T I g R hr hd hs hs') fun i hi => (hq i hi).trans ?_
  rw [master,pull_finset_sup]
  refine Finset.sup_mono_fun fun j _ => ?_
  rw [tuple_pull]
  have hq' : ((T.F I (g i)).pull T.lit).Stable := (T.stable_F I _).pull T.literal
  exact pull_mono _ (hq' (fun _ => modO _ (n:𝓞 E)))

end
end Erdos137.Price
#print axioms Erdos137.Price.sum_under_master
