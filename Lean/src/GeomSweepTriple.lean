import GeomSweepTracks

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open Filter Topology Finset
open scoped Classical BigOperators

section
variable {α β : Type} [TopologicalSpace β] [AddCommGroup β] {l : Filter α}

def TriLimit (l : Filter α) (f g h : α → β) : Prop :=
  ∃ u v : β, Tendsto f l (𝓝 u) ∧ Tendsto g l (𝓝 v) ∧ Tendsto h l (𝓝 (u-v))

namespace TriLimit
theorem pi {I : Type} {f g h : α → I → β}
    (H : ∀ i, TriLimit l (fun t => f t i) (fun t => g t i) (fun t => h t i)) :
    TriLimit l f g h := by
  unfold TriLimit at H
  choose u v hu hv he using H
  exact ⟨u,v,tendsto_pi_nhds.mpr hu,tendsto_pi_nhds.mpr hv,tendsto_pi_nhds.mpr he⟩

variable [ContinuousAdd β]
theorem add {f g h f' g' h' : α → β} (H : TriLimit l f g h) (H' : TriLimit l f' g' h') :
    TriLimit l (fun t => f t + f' t) (fun t => g t + g' t) (fun t => h t + h' t) := by
  obtain ⟨x,y,hx,hy,he⟩ := H
  obtain ⟨a,b,ha,hb,hh⟩ := H'
  refine ⟨x+a,y+b,hx.add ha,hy.add hb,?_⟩
  rw [add_sub_add_comm]
  exact he.add hh

theorem sum {I : Type} {f g h : α → I → β} (s : Finset I)
    (H : ∀ i ∈ s, TriLimit l (fun t => f t i) (fun t => g t i) (fun t => h t i)) :
    TriLimit l (fun t => ∑ i ∈ s, f t i) (fun t => ∑ i ∈ s, g t i)
      (fun t => ∑ i ∈ s, h t i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,0,tendsto_const_nhds,tendsto_const_nhds,
      by rw [sub_self]; exact tendsto_const_nhds⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (H i (mem_insert_self _ _)).add (ih fun j hj => H j (mem_insert_of_mem hj))
end TriLimit

end

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (a : disk G P g m hk v n)
open Filter Topology

variable {α : Type} {l : Filter α} 
variable {R S V : α → Tape (pin G D m) n}
  (r : Tracks G P g m hk v a l R)
  (s : Tracks G P g m hk v a l S)
  (w : Tracks G P g m hk v a l V)
  (hsrc : ∀ q, TriLimit l (fun t => (R t).src q) (fun t => (S t).src q)
    (fun t => (V t).src q))
  (ht : ∀ i, TriLimit l (fun t => (R t).slot i (n+2)) (fun t => (S t).slot i (n+2))
    (fun t => (V t).slot i (n+2)))

include r s w hsrc ht
theorem track_slot (p : Selected (pin G D m) n) (j : ℕ) (hj : j ≤ n+2) :
    TriLimit l (fun t => (R t).slot p j) (fun t => (S t).slot p j)
      (fun t => (V t).slot p j) := by
  by_cases hj' : j = n+2
  · subst j; exact ht p
  let q := beginAt (pin G D m) p + j
  let i : Edge G (D := D) m n q := ⟨(p,⟨j,by omega⟩),rfl⟩
  have hn : TriLimit l (fun t => (R t).next q) (fun t => (S t).next q)
      (fun t => (V t).next q) := by
    refine TriLimit.pi fun k => ?_
    exact track_slot k.val.1 (k.val.2.val+1) k.val.2.isLt
  obtain ⟨u,u',hr,hs,hw⟩ := hsrc q
  obtain ⟨x,x',hr',hs',hw'⟩ := hn
  refine ⟨_,_,(r.step q u x hr hr').1 i,(s.step q u' x' hs hs').1 i,?_⟩
  rw [← Pi.sub_apply,← idealMove_sub]
  exact (w.step q _ _ hw hw').1 i
termination_by last (D ⊕ G.Col) n + 2 - (beginAt (pin G D m) p + j)
decreasing_by
  have hkk : beginAt (pin G D m) k.val.1 + k.val.2.val = q := k.property
  have ht' := Device.early i
  dsimp [q] at hkk ht'
  omega

theorem track_out :
    TriLimit l (fun t => (R t).output) (fun t => (S t).output) (fun t => (V t).output) := by
  refine TriLimit.pi fun i => ?_
  unfold Tape.output
  refine (track_slot G P g m hk v a r s w hsrc ht i 0 (Nat.zero_le _)).add ?_
  refine TriLimit.sum _ fun q hq => ?_
  have hn : TriLimit l (fun t => (R t).next q) (fun t => (S t).next q)
      (fun t => (V t).next q) :=
    TriLimit.pi fun k => track_slot G P g m hk v a r s w hsrc ht k.val.1
      (k.val.2.val+1) k.val.2.isLt
  obtain ⟨u,u',hr,hs,hw⟩ := hsrc q
  obtain ⟨x,x',hr',hs',hw'⟩ := hn
  refine ⟨_,_,(r.step q u x hr hr').2 i (mem_range.mp hq),
    (s.step q u' x' hs hs').2 i (mem_range.mp hq),?_⟩
  rw [← idealAdd_sub]
  exact (w.step q _ _ hw hw').2 i (mem_range.mp hq)


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.track_slot
#print axioms Erdos137.Relative.Multiplex.Gather.track_out
