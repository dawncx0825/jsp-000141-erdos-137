import PriceFlag

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable {α : Type} [Fintype α]
  (r : α → ∀ i, Y i →+ T.X i)
  (Q : BProbe L I T.X)
  (A : BProbe L I Y)

def term (a : P.R) (f : ∀ i, Y i →+ T.X i) := fun i => (T.C.act a i).comp (f i)

def word (c : α → P.R) := ∑ k, term T (c k) (r k)

theorem term_le (hQ : Q.Stable) (f : ∀ i, Y i →+ T.X i)
    (h : Q.pull f ≤ A) (a : P.R) : Q.pull (term T a f) ≤ A := by
  refine (pull_pull Q (T.C.act a) f).symm.trans_le ?_
  exact (pull_mono _ (T.C.star_le hQ a)).trans h

theorem word_le (hQ : Q.Stable) (h : ∀ i, Q.pull (r i) ≤ A) (c : α → P.R) :
    Q.pull (word T r c) ≤ A := by
  unfold word
  generalize (univ : Finset α) = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,pull_zero]; exact bot_le
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (pull_add_le _ _ _).trans (sup_le (term_le T I Q A hQ _ (h i) _) ih)

theorem word_mix (hQ : Q.Stable) {x y : α → P.R}
    (hx : Q.pull (word T r x) ≤ A) (hy : Q.pull (word T r y) ≤ A) (a : P.R) :
    Q.pull (word T r (fun k => x k + a*y k)) ≤ A := by
  let z := word T r x + term T a (word T r y)
  refine (pull_congr Q (g:=z) ?_).trans_le
    ((pull_add_le _ _ _).trans (sup_le hx (term_le T I Q A hQ _ hy _)))
  filter_upwards [eventually_all.mpr (fun k => T.C.add (x k) (a*y k)),
    eventually_all.mpr (fun k => T.C.mul a (y k))] with i h₁ h₂ t
  simp only [z,word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,Pi.add_apply,
    AddMonoidHom.add_apply,AddMonoidHom.comp_apply,Coeff.act_apply,h₁,h₂,
    add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem pull_remove (hQ : Q.Stable) {f g : ∀ i, Y i →+ T.X i}
    (hf : Q.pull (f+g) ≤ A) (hg : Q.pull g ≤ A) : Q.pull f ≤ A := by
  have hn : Q.pull (-g) ≤ A := by
    have h := pull_mono g (hQ (fun _ => -1))
    rw [pull_pull] at h
    refine (pull_congr Q ?_).trans_le (h.trans hg)
    exact .of_forall fun i t => (neg_one_mul (g i t)).symm
  simpa using (pull_add_le Q (f+g) (-g)).trans (sup_le hf hn)

variable {n : ℕ}

omit [∀ i, Finite (Y i)] in
theorem word_split (v : Fin (n+1) → ∀ i, Y i →+ T.X i) (x : Fin (n+1) → P.R) :
    word T v x = term T (x 0) (v 0) + word T (fun k => v (Fin.succ k)) (fun k => x k.succ) :=
  Fin.sum_univ_succ _

end
end Erdos137.Price
#print axioms Erdos137.Price.word_mix
