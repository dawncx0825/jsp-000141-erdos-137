import PriceUnitWire
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E S J X : Type} [Field E] {T D : Request S J X} {w k : ℕ}
    (L : Lane E T D w k) (s : S ⊕ X) (h : ℕ)

theorem right_vol :
    Vol (fromCols (rightGate L s h) (of fun i (_ : Opt (h ≤ D.sink.inlet s)) =>
      rightPort L s h i)) 1 := by
  have hO : ([D.sink.inlet] ++ D.sink.inputs w k).length = 2*k+1 := by simp [(D.counts w k).2.2.1]
  let g := rowOrder _ hO s
  have hl (i : Fin 1) : g (dstEnd k (.inl i)) = D.sink.inlet s := by
    rw [Subsingleton.elim i 0]
    exact rowOrder_left [D.sink.inlet] (D.sink.inputs w k) rfl (D.counts w k).2.2.1
      (by omega : 1+2*k=2*k+1) s 0
  have hr (i : Fin (2*k)) : g (dstEnd k (.inr i)) = Lane.freeOrder D w k s i :=
    rowOrder_right [D.sink.inlet] (D.sink.inputs w k) rfl (D.counts w k).2.2.1
      (by omega : 1+2*k=2*k+1) s i
  let e : Live (Lane.freeOrder D w k s) h ⊕ Opt (h ≤ D.sink.inlet s) ≃ Live g h :=
    (Equiv.sumComm _ _).trans (((Equiv.sumCongr (aux _) (Equiv.refl _)).trans
      (pairLive (fun _ => h ≤ D.sink.inlet s) (fun i => h ≤ Lane.freeOrder D w k s i))).trans
      (Equiv.subtypeEquiv (dstEnd k) (by rintro (i|i) <;> simp [hl,hr])))
  obtain ⟨x,hx⟩ := L.sink.wire_cut hO (D.counts w k).2.2.2 s h
  have hm := (at_cut hx).transpose.reindex (Equiv.refl _) e
  refine vol_convert hm ?_
  intro i j
  cases j <;> rfl

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.right_vol
