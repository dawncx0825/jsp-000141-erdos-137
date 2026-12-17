import PriceLayerRows
import ScalarFrameCoordinate

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

open Scalar
variable {α β : Type} [Fintype α] [DecidableEq α] [Finite β]
    (A : BProbe L I (fun _ => β → b.alphabet K))
    (q : α → ℕ) (r : α → Form (b.alphabet K) β)

def rowJet (s : Jets.Slot p K) (j : ℕ) (g : Strip b) (x : Form (b.alphabet K) β) :=
  (T.jet I s j g).pull (literalRow T x.toAddMonoidHom)

def pile (s : Jets.Slot p K) (g : Strip b) :=
  univ.sup fun i => rowJet T I s (q i) g (r i)

omit [DecidableEq α] in
theorem pile_aux {Ω : Type*} [SemilatticeSup Ω] [OrderBot Ω]
    (N : ℕ) (hq : ∀ i, q i ≤ N) (Q : ℕ → α → Ω) (hz : ∀ i, Q 0 i = ⊥) :
    (univ.sup fun i => Q (q i) i) ≤
    (range N).sup (fun j => univ.sup fun i : Live q (j+1) => Q (j+1) i.val) := by
  refine Finset.sup_le fun i _ => ?_
  cases h : q i with
  | zero => rw [hz];exact bot_le
  | succ k =>
    have hk : k < N := by have h' := hq i; omega
    refine Finset.le_sup_of_le (f:=fun j => univ.sup fun a : Live q (j+1) => Q (j+1) a.val)
      (mem_range.mpr hk) ?_
    let a : Live q (k+1) := ⟨i,h.ge⟩
    exact Finset.le_sup (s:=univ) (f:=fun b : Live q (k+1) => Q (k+1) b.val) (mem_univ a)

omit [DecidableEq α] in
theorem pile_prev {Ω : Type*} [SemilatticeSup Ω] [OrderBot Ω]
    (Q : ℕ → α → Ω) (hz : ∀ i, Q 0 i = ⊥)
    (j : ℕ) (a : Live q (j+1)) :
    Q j a.val ≤ (range j).sup (fun h => univ.sup fun i : Live q (h+1) => Q (h+1) i.val) := by
  cases j with
  | zero => rw [hz]; exact bot_le
  | succ j =>
    let t : Live q (j+1) := ⟨a.val,(Nat.le_succ _).trans a.property⟩
    refine Finset.le_sup_of_le (f:=fun h => univ.sup fun i : Live q (h+1) => Q (h+1) i.val)
      (mem_range.mpr (Nat.lt_succ_self j)) ?_
    exact Finset.le_sup (f:=fun i : Live q (j+1) => Q (j+1) i.val) (mem_univ t)

set_option maxHeartbeats 600000 in
theorem pile_defect (hs : s.1 ≤ b.shifts) (hg : g.On D)
    (N : ℕ) (hn : 2*N ≤ b.n) (hq : ∀ i, q i ≤ N)
    (M : ∀ j, Matrix (Live q j) (Live q j) (𝓞 K))
    (hm : ∀ j < N, ((M (j+1)).det : K) ≠ 0)
    (hw : ∀ j < N, ∀ k, rowJet T I s (j+1) g
      (mixO (fun i : Live q (j+1) => r i.val) (M (j+1) k)) ≤ A) :
    (pile T I q r s g).defect A ≤
      ∑ j ∈ range N, D.width * (Scalar.price (s.2 ((M (j+1)).det:K)) / (p.val:ℝ)^s.1) := by
  let F (j : ℕ) := univ.sup fun i : Live q (j+1) => rowJet T I s (j+1) g (r i.val)
  let Q := fun j i => rowJet T I s j g (r i)
  have hz : ∀ i, Q 0 i = ⊥ := by simp [Q,rowJet,T.jet_zero I hs]
  have hu : pile T I q r s g ≤ (range N).sup F := pile_aux q N hq Q hz
  refine (defect_mono hu le_rfl).trans (ordered_defects I A F _ N ?_)
  intro j hj
  refine layer_literal T I ((range j).sup F ⊔ A) hs (j:=j) (by omega) hg (fun i : Live q (j+1) => r i.val)
    (M (j+1)) (hm j hj) ?_ (fun k => (hw j hj k).trans le_sup_right)
  exact fun k => (pile_prev q Q hz j k).trans le_sup_left

end
end Erdos137.Price
#print axioms Erdos137.Price.pile_defect
