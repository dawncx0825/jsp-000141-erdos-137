import PriceBank
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E S J X : Type} [Field E] {T D : Request S J X} {w k : ℕ}
    (L : Lane E T D w k) (s : S ⊕ X) (h : ℕ)

def srcEnd (k : ℕ) : Fin (4*k+2) ⊕ Fin 1 ≃ Fin (4*k+3) := joinFin (by omega)
def dstEnd (k : ℕ) : Fin 1 ⊕ Fin (2*k) ≃ Fin (2*k+1) := joinFin (by omega)
abbrev Src := Live (Lane.srcOrder T w k s) h
abbrev Early := Live (Lane.earlyOrder T w k s) h
abbrev Free := Live (Lane.freeOrder D w k s) h
abbrev Late := Live (Lane.lateOrder D w k s) h

def leftGate : Matrix (Src (T:=T) (w:=w) (k:=k) s h) (Early (T:=T) (w:=w) (k:=k) s h) E :=
  of fun i j => runRows L.forward i.val (srcEnd k (.inl j.val))
def leftPort (i : Src (T:=T) (w:=w) (k:=k) s h) :=
  runRows L.forward i.val (srcEnd k (.inr 0))
def rightGate : Matrix (Late (D:=D) (w:=w) (k:=k) s h) (Free (D:=D) (w:=w) (k:=k) s h) E :=
  of fun i j => runRows L.backward (dstEnd k (.inr j.val)) i.val
def rightPort (i : Late (D:=D) (w:=w) (k:=k) s h) :=
  runRows L.backward (dstEnd k (.inl 0)) i.val

def pairLive {A B : Type} (p : A → Prop) (q : B → Prop) :
    Subtype p ⊕ Subtype q ≃ Subtype (Sum.elim p q) where
  toFun
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr i => ⟨.inr i.val,i.property⟩
  invFun
    | ⟨.inl i,hi⟩ => .inl ⟨i,hi⟩
    | ⟨.inr i,hi⟩ => .inr ⟨i,hi⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i|i,h⟩ <;> rfl

def aux (p : Prop) : Opt p ≃ {i : Fin 1 // p} where
  toFun i := ⟨0,i.property⟩
  invFun i := ⟨(),i.property⟩
  left_inv _ := rfl
  right_inv i := Subtype.ext (Subsingleton.elim _ _)

theorem vol_convert {A B : Type} [Fintype B] [DecidableEq B] {M N : Matrix A B E} {x : E}
    (h : Vol M x) (hn : ∀ i j, N i j = M i j) : Vol N x :=
  (Matrix.ext hn).symm ▸ h

theorem left_vol :
    Vol (fromCols (leftGate L s h) (of fun i (_ : Opt (h ≤ T.sink.inlet s)) =>
      leftPort L s h i)) 1 := by
  have hO : (T.residues w k ++ [T.sink.inlet]).length = 4*k+3 := by simp [(T.counts w k).2.1]
  let g := rowOrder _ hO s
  have hl (i : Fin (4*k+2)) : g (srcEnd k (.inl i)) = Lane.earlyOrder T w k s i :=
    rowOrder_left (T.residues w k) [T.sink.inlet] (T.counts w k).2.1 rfl (by omega : 4*k+2+1=4*k+3) s i
  have hr (i : Fin 1) : g (srcEnd k (.inr i)) = T.sink.inlet s := by
    rw [Subsingleton.elim i 0]
    exact rowOrder_right (T.residues w k) [T.sink.inlet] (T.counts w k).2.1 rfl (by omega : 4*k+2+1=4*k+3) s 0
  let e : Live (Lane.earlyOrder T w k s) h ⊕ Opt (h ≤ T.sink.inlet s) ≃ Live g h :=
    ((Equiv.sumCongr (Equiv.refl _) (aux _)).trans (pairLive (fun i => h ≤ Lane.earlyOrder T w k s i) (fun _ => h ≤ T.sink.inlet s))).trans
      (Equiv.subtypeEquiv (srcEnd k) (by rintro (i|i) <;> simp [hl,hr]))
  obtain ⟨x,hx⟩ := L.source.wire_cut (T.counts w k).1 hO s h
  have hm := (at_cut hx).reindex (Equiv.refl _) e
  refine vol_convert hm ?_
  intro i j
  cases j <;> rfl

end
end Erdos137.Price.Vol
