import GeomOrdinaryA4

/- Distribute each sheet and each terminal exactly once over the
   partition of clock paths. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (s : Strand G D n) {κ M ε : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E) [Fintype X] [Nonempty X]

omit [Fintype X] [Nonempty X] in
theorem partition_sum (f : Paths G D n → ℝ) :
    ∑ i, f i = (∑ s : Strand G D n, f (path G s)) +
      ∑ m : Mark G, ∑ p : Clock.Selected (pin G D m) n, f p.val := by
  rw [← (partition G D n).sum_comp f,Fintype.sum_sigma,Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    change (∑ _ : Unit, f (path G s)) = _
    simp

omit [Fintype X] [Nonempty X] in
theorem ordinary_unwind (a : WindowProtocol (D ⊕ G.Col) n → D → ℝ) :
    (∑ s : Strand G D n, ∑ j, a (Clock.page (path G s) j) s.1) = ∑ f, ∑ i, a f i := by
  rw [Fintype.sum_sigma,sum_comm (f := a)]
  refine sum_congr rfl fun i _ => ?_
  rw [← (line (.inl i : D ⊕ G.Col)).sum_comp (fun f => a f i),Fintype.sum_prod_type_right]
  rfl

def finalCharge (p : Paths G D n) :=
  Clock.tip (G.mux P) g n p * Clock.q (G.mux P) p.1 / 2 +
  Clock.tip (G.mux P) g n p * tail G P p.1

def ordinaryDue (s : Strand G D n) :=
  (∑ j, Ordinary.charge P ((G.mux P).factor g (Clock.page (path G s) j)) v s.1) +
    finalCharge G P g (path G s)

def markerDue (n : ℕ) (m : Mark G) :=
  (∑ s : WindowProtocol (D ⊕ G.Col) n,
    (G.group m.1).gain κ ((G.mux P).factor g s) *
      (G.group m.1).nodeBill hk m.2 v.embedding) +
  ∑ p : Clock.Selected (pin G D m) n, finalCharge G P g p.val

omit [Nonempty X] in
theorem due_le : due G P g s v ≤ ordinaryDue G P g v s := by
  unfold due ordinaryDue finalCharge
  refine add_le_add le_rfl (le_add_of_nonneg_left ?_)
  exact div_nonneg (mul_nonneg
    ((G.mux P).factor g (Clock.page (path G s) (Fin.last n))).property.le
    (div_nonneg (P.win s.1).cut.I.mass_pos.le (P.base s.1).hi_pos.le)) zero_le_two

omit [Nonempty X] in
theorem balance (n : ℕ) :
    (Calibrated.ledger G P hk g n).norm (G.mux P) g (tail G P) v =
      (∑ s : Strand G D n, ordinaryDue G P g v s) + ∑ m, markerDue G P g hk v n m := by
  rw [Ledger.norm,add_assoc,← sum_add_distrib,partition_sum G]
  have hw := ordinary_unwind G (n := n)
    (fun a i => Ordinary.charge P ((G.mux P).factor g a) v i)
  have hm : (∑ a : WindowProtocol (D ⊕ G.Col) n, Posted.marks G hk ((G.mux P).factor g a) v) =
      ∑ m : Mark G, ∑ a : WindowProtocol (D ⊕ G.Col) n,
        (G.group m.1).gain κ ((G.mux P).factor g a) *
          (G.group m.1).nodeBill hk m.2 v.embedding := by
    conv_rhs => rw [sum_comm]
    simp only [Posted.marks,Fintype.sum_sigma]
  unfold markerDue ordinaryDue
  conv_rhs => rw [sum_add_distrib,sum_add_distrib,hw,← hm]
  simp only [Calibrated.ledger,sum_add_distrib,finalCharge]
  ring

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.balance
