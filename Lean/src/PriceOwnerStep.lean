import PriceOwner

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting Erdos137.Price
open scoped Classical
noncomputable section
variable {E I X : Type} [Field E] [NumberField E] [Fintype I] {S C : I → Type}
    {N w k : ℕ} {m d : I → ℕ}
    {T D : ∀ i, ℕ → Request (S i) (C i) X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : ∀ i, Chain E (Space E N) (S i × ℕ)}
    (P : ∀ i, Cabinet (A i) (T i) (D i) B hb (m i) (d i) w k) (l : ℕ)
    (s : ∀ i, S i ⊕ X) (h : ℕ) {i : I} {u : S i} (a : Piece E (2*N))

set_option maxHeartbeats 850000 in
theorem one_open (hh : 0 < h) (hi : s i = .inl u) (hout : ∀ j, j ≠ i → ∃ x, s j = .inr x)
    (g : (P i).middle.Move l u h a) :
    Vol (Vol.groupCut (T:=T) (D:=D) (fun j => (P j).middle.act l)
      (change a.R a.det).symm s h a.q) (g.factor^2) := by
  have cov : ∀ j : Stage.ActiveAux (D i) (m i) u h, ∃ b t, (P i).middle.lane b t = j.val := by
    intro j
    apply (P i).middle.active_lane
    by_contra hn
    have hj : h ≤ (D i j.val).sink.inlet (.inl u) := j.property
    rw [(P i).unused_zero j.val (le_of_not_gt hn)] at hj
    omega
  have gv := (P i).middle.stage_vol l u a h cov g
  refine Vol.transport gv (Vol.sole T m s h hi hout hh)
    (Equiv.sumCongr (Equiv.refl _) (Vol.sole D m s h hi hout hh)) ?_
  intro j b
  cases b with
  | inl b => rfl
  | inr b =>
    change (if e : i = i then ((P i).middle.act l (Pi.single j.val 1)).2 (e ▸ b.val) else 0) = _
    rw [dite_eq_left rfl]
    rfl
end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.one_open
