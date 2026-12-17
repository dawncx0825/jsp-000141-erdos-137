import ScalarFrameCoherent

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [LinearOrder J] {h : ℕ}

def First (j : J) (y : J → E) :=
  y j = 1 ∧ ∀ i, i < j → y i = 0

def Routed (q : I → ℕ) (d : J → ℕ) (h : ℕ) (f : (I → E) → J → E) :=
  ∀ j, h ≤ d j → ∃ x ∈ active E q h, First j (f x)

variable [Fintype I] [Fintype J] {q : I → ℕ} {d : J → ℕ} {C : Matrix I J E}

omit [Fintype J] in
theorem Cutting.routed {x : Live d h → I → E} (hx : Cutting q d h C x)
    (f : (I → E) → J → E) (hf : ∀ z, z ᵥ* C = f z) :
    Routed q d h f := by
  intro j hj
  let a : Live d h := ⟨j,hj⟩
  have hz (i : J) (hi : i < j) : (x a ᵥ* C) i = 0 := by
    have ht := hx.2 a i hi.le
    rw [ite_eq_right (show i ≠ a.val from hi.ne)] at ht
    exact ht.zero.mpr rfl
  have he := hx.2 a j le_rfl
  rw [ite_eq_left (show j = a.val from rfl)] at he
  rcases he with he | he
  · refine ⟨x a,hx.1 a,?_⟩
    rw [← hf]
    exact ⟨he,hz⟩
  · refine ⟨-x a,Submodule.neg_mem _ (hx.1 a),?_⟩
    rw [← hf,neg_vecMul]
    exact ⟨by simp [he],fun i hi => by simp [hz i hi]⟩

omit [Fintype J] in
theorem Routed.cutting (f : (I → E) → J → E)
    (hf : ∀ z, z ᵥ* C = f z) (hR : Routed q d h f) :
    ∃ x, Cutting q d h C x := by
  choose x hx he using fun j : Live d h => hR j.val j.property
  refine ⟨x,hx,fun j i hi => ?_⟩
  rw [hf]
  rcases hi.eq_or_lt with rfl | ht
  · exact Or.inl (by simp [(he j).1])
  exact Or.inl (by rw [ite_eq_right ht.ne,(he j).2 _ ht])

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Sink.Wired
open Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E S : Type} [Field E] {n d m : ℕ} {xs ys : List (S → ℕ)}
    (C : Wired E S xs ys d) (hi : xs.length = n) (ho : ys.length = m)

theorem routed (s : S) (h : ℕ) :
    Routed (rowOrder xs hi s) (rowOrder ys ho s) h (C.toCircuit.run hi ho) := by
  obtain ⟨x,hx,_⟩ := C.wire_cut hi ho s h
  exact hx.routed _ (run_rows _)

end
end Erdos137.Scalar.Sink.Wired

namespace Erdos137.Scalar.Sink
open Module Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {S : Type} {m n t : ℕ}

theorem rowOrder_left (xs ys : List (S → ℕ)) (hx : xs.length = m) (hy : ys.length = n)
    (ht : m+n=t) (s : S) (i : Fin m) :
    rowOrder (xs++ys) (by simp [hx,hy,ht]) s (joinFin ht (.inl i)) = rowOrder xs hx s i := by
  simp only [rowOrder,List.get_eq_getElem,joinFin,Equiv.trans_apply,finCongr_apply,
    Fin.val_cast,finSumFinEquiv_apply_left,Fin.val_castAdd]
  rw [List.getElem_append_left (by rw [hx]; exact i.isLt)]

theorem rowOrder_right (xs ys : List (S → ℕ)) (hx : xs.length = m) (hy : ys.length = n)
    (ht : m+n=t) (s : S) (i : Fin n) :
    rowOrder (xs++ys) (by simp [hx,hy,ht]) s (joinFin ht (.inr i)) = rowOrder ys hy s i := by
  simp only [rowOrder,List.get_eq_getElem,joinFin,Equiv.trans_apply,finCongr_apply,
    Fin.val_cast,finSumFinEquiv_apply_right,Fin.val_natAdd]
  rw [List.getElem_append_right (by rw [hx]; omega)]
  apply congrFun
  congr 1
  omega

namespace Lane
variable {E J X : Type} [Field E] {T D : Request S J X} {w k : ℕ}
    (L : Lane E T D w k) (s : S ⊕ X)

def srcOrder (T : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (T.inputs w k) (T.counts w k).1 s

def earlyOrder (T : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (T.residues w k) (T.counts w k).2.1 s

def freeOrder (D : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (D.sink.inputs w k) (D.counts w k).2.2.1 s

def lateOrder (D : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (D.sink.residues w k) (D.counts w k).2.2.2 s

def inputOrder (T D : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (n:=6*k+3) (T.inputs w k ++ D.sink.inputs w k) (by
    rw [List.length_append,(T.counts w k).1,(D.counts w k).2.2.1]; omega) s

def outputOrder (T D : Request S J X) (w k : ℕ) (s : S ⊕ X) :=
  rowOrder (n:=6*k+3) (T.residues w k ++ D.sink.residues w k) (by
    rw [List.length_append,(T.counts w k).2.1,(D.counts w k).2.2.2]; omega) s

theorem join_input (h : ℕ) (x : Fin (4*k+3) → E) (y : Free E k)
    (hx : x ∈ active E (srcOrder T w k s) h) (hy : y ∈ active E (freeOrder D w k s) h) :
    (split k).symm (x,y) ∈ active E (inputOrder T D w k s) h := by
  let e := joinFin (by omega : 4*k+3+2*k=6*k+3)
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective i
  rw [← hj] at hi ⊢
  have he := (split k).apply_symm_apply (x,y)
  cases j with
  | inl j =>
    rw [show (split k).symm (x,y) (e (.inl j)) = x j from congrFun (congrArg Prod.fst he) j]
    apply hx
    exact (rowOrder_left _ _ (T.counts w k).1 (D.counts w k).2.2.1 (by omega : 4*k+3+2*k=6*k+3)
      s j).symm.trans_lt hi
  | inr j =>
    rw [show (split k).symm (x,y) (e (.inr j)) = y j from congrFun (congrArg Prod.snd he) j]
    apply hy
    exact (rowOrder_right _ _ (T.counts w k).1 (D.counts w k).2.2.1 (by omega : 4*k+3+2*k=6*k+3)
      s j).symm.trans_lt hi

theorem early (h : ℕ) (i : Fin (4*k+2)) (hi : h ≤ earlyOrder T w k s i) :
    ∃ x ∈ active E (srcOrder T w k s) h, First i (emit k (L.forward x)).1 := by
  let e := joinFin (by omega : (4*k+2)+1=4*k+3)
  have he := rowOrder_left (T.residues w k) [T.sink.inlet] (T.counts w k).2.1 rfl
    (by omega : (4*k+2)+1=4*k+3) s i
  obtain ⟨x,hx,hl⟩ := L.source.routed (T.counts w k).1
    (by simp [(T.counts w k).2.1]) s h (e (.inl i)) (hi.trans_eq he.symm)
  exact ⟨x,hx,hl.1,fun j hj => hl.2 (e (.inl j)) hj⟩

theorem inlet (h : ℕ) (a : E) (ha : T.sink.inlet s < h → a = 0) :
    ∃ x ∈ active E (srcOrder T w k s) h, emit k (L.forward x) = (0,a) := by
  by_cases hz : a = 0
  · exact ⟨0,Submodule.zero_mem _,by simp [hz]; rfl⟩
  let e := joinFin (by omega : (4*k+2)+1=4*k+3)
  have he := rowOrder_right (T.residues w k) [T.sink.inlet] (T.counts w k).2.1 rfl
    (by omega : (4*k+2)+1=4*k+3) s 0
  have ht : h ≤ T.sink.inlet s := le_of_not_gt (mt ha hz)
  obtain ⟨x,hx,hl⟩ := L.source.routed (T.counts w k).1
    (by simp [(T.counts w k).2.1]) s h (e (.inr 0)) (ht.trans_eq he.symm)
  have hy : emit k (L.forward x) = (0,1) := by
    exact Prod.ext (funext fun i => hl.2 (e (.inl i)) i.isLt) hl.1
  refine ⟨a • x,Submodule.smul_mem _ _ hx,?_⟩
  rw [map_smul,map_smul,hy]
  simp

theorem late (h : ℕ) (i : Fin (2*k+1)) (hi : h ≤ lateOrder D w k s i) :
    ∃ (a : E) (y : Free E k), (D.sink.inlet s < h → a = 0) ∧
      y ∈ active E (freeOrder D w k s) h ∧ First i (L.backward ((accept k).symm (a,y))) := by
  obtain ⟨x,hx,hl⟩ := L.sink.routed (n:=2*k+1) (by simp [(D.counts w k).2.2.1])
    (D.counts w k).2.2.2 s h i hi
  let e := joinFin (by omega : 1+(2*k)=2*k+1)
  refine ⟨(accept k x).1,(accept k x).2,fun h => hx (e (.inl 0)) h,?_,?_⟩
  · intro j hj
    apply hx (e (.inr j))
    exact (rowOrder_right [D.sink.inlet] (D.sink.inputs w k) rfl (D.counts w k).2.2.1
      (by omega : 1+(2*k)=2*k+1) s j).trans_lt hj
  · change First i (L.backward ((accept k).symm (accept k x)))
    rw [LinearEquiv.symm_apply_apply]
    exact hl

end Lane
end
end Erdos137.Scalar.Sink


namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting Chain
open scoped Classical
noncomputable section

private theorem insert_at {α : Type} (xs : List α) (m : ℕ) (hm : m ≤ xs.length) (a : α)
    (i : ℕ) (hi : i < (xs.take m ++ a :: xs.drop m).length) :
    (xs.take m ++ a :: xs.drop m)[i] =
      if e : i = m then a else xs[if i < m then i else i-1]'(by
        rw [List.length_append,List.length_cons,List.length_drop,List.length_take] at hi; split <;> omega) := by
  have ht : (xs.take m).length = m := by simp [List.length_take,hm]
  by_cases h : i < m
  · simp only [List.getElem_append_left (by omega : i < (xs.take m).length),List.getElem_take,dite_eq_right h.ne,ite_eq_left h]
  rw [List.getElem_append_right (by omega : (xs.take m).length ≤ i)]
  by_cases e : i = m
  · subst i
    simp [ht]
  simp only [dite_eq_right e,ite_eq_right h]
  have hg : i-(xs.take m).length = (i-m-1)+1 := by omega
  simp only [hg,List.getElem_cons_succ,List.getElem_drop]
  congr 1
  omega

private theorem splice_at {α : Type} (xs ys : List α) (a : α)
    (i : ℕ) (hi : i < (xs ++ a :: ys).length) :
    (xs ++ a :: ys)[i] =
      if e : i = xs.length then a else (xs++ys)[if i < xs.length then i else i-1]'(by
        simp only [List.length_append,List.length_cons] at hi ⊢; split <;> omega) := by
  by_cases h : i < xs.length
  · simp only [List.getElem_append_left h,dite_eq_right h.ne,ite_eq_left h]
  rw [List.getElem_append_right (by omega : xs.length ≤ i)]
  by_cases e : i = xs.length
  · subst i; simp
  simp only [dite_eq_right e,ite_eq_right h,List.getElem_append_right (by omega : xs.length ≤ i-1)]
  have hg : i-xs.length = (i-1-xs.length)+1 := by omega
  simp only [hg,List.getElem_cons_succ]

namespace Stage
variable {E S C X : Type} [Field E] [NumberField E] {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)}
    (P : Stage A T D B hb m d) (l : ℕ) (s : S) (a : Piece E (2*N))

theorem exit_len : (P.exitList l s a).length = (P.xs++P.ys).length + 1 := by
  simp only [exitList,List.length_append,List.length_cons,List.length_drop,List.length_take,
    pieces,List.length_ofFn]
  omega

def center : Fin (P.exitList l s a).length :=
  ⟨P.xs.length,by rw [exit_len,List.length_append]; omega⟩

def shift (j : Fin (P.xs++P.ys).length) : Fin (P.exitList l s a).length :=
  ⟨if j.val < P.xs.length then j.val else j.val+1,by rw [exit_len]; split <;> omega⟩

theorem center_piece : (P.exitList l s a).get (P.center l s a) = a := by
  have ht : P.xs.length ≤ (pieces P.rest l s).length := by simp [pieces]
  rw [List.get_eq_getElem]
  exact (insert_at _ _ ht a _ _).trans (dite_eq_left rfl)

theorem shift_piece (j : Fin (P.xs++P.ys).length) :
    (P.exitList l s a).get (P.shift l s a j) = rackPiece P.rest l s j := by
  have ht : P.xs.length ≤ (pieces P.rest l s).length := by simp [pieces]
  simp only [List.get_eq_getElem,exitList,shift]
  rw [insert_at _ _ ht,dite_eq_right (by split <;> omega)]
  simp only [pieces,List.getElem_ofFn]
  congr 1
  ext
  split_ifs <;> first | rfl | omega | simp

theorem center_entry : P.entry l s a (P.center l s a) = A.read := by
  have he : P.fs.length = P.xs.length := P.built.device.1.length
  simp only [entry,List.get_eq_getElem,Fin.val_cast,center]
  rw [splice_at,dite_eq_left he.symm]

theorem shift_entry (j : Fin (P.xs++P.ys).length) :
    P.entry l s a (P.shift l s a j) = (P.fs ++ P.gs).get (Fin.cast P.len.symm j) := by
  have he : P.fs.length = P.xs.length := P.built.device.1.length
  simp only [entry,List.get_eq_getElem,Fin.val_cast,shift]
  rw [splice_at,dite_eq_right (by split <;> omega)]
  congr 1
  split_ifs <;> omega

def lane (j : Fin (P.xs++P.ys).length) (i : Fin (2*N+1)) : Fin m :=
  ⟨j.val*(2*N+1)+i.val,by
    have hh := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hh
    exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (hh.trans P.hd)⟩

theorem active_lane (j : Fin m) (hj : j.val < (P.xs++P.ys).length*(2*N+1)) :
    ∃ b i, P.lane b i = j := by
  refine ⟨⟨j.val/(2*N+1),(Nat.div_lt_iff_lt_mul (by omega : 0 < 2*N+1)).mpr hj⟩,
    ⟨j.val%(2*N+1),Nat.mod_lt _ (by omega)⟩,Fin.ext ?_⟩
  exact Nat.div_add_mod' _ _

theorem projected_main (x : Fin m → E) (i : Fin (2*N+1)) :
    P.project l s a x (toLex (P.center l s a,i)) =
      (Frame.change a.R a.det).symm (P.act l x).1 i := by
  change (Frame.change ((P.exitList l s a).get (P.center l s a)).R
    ((P.exitList l s a).get (P.center l s a)).det).symm
      (P.entry l s a (P.center l s a) (P.initial l x)) i = _
  rw [P.center_piece,P.center_entry]
  rfl

theorem residual_at (x : A.U) (j : Fin (P.xs++P.ys).length) (i : Fin (2*N+1)) :
    P.residual l x (P.lane j i) = (rackMap P.rest l).symm (bank _ P.len x) j i := by
  let y := (rackMap P.rest l).symm (bank _ P.len x)
  let z := (reshape (E:=E) (d:=(P.xs++P.ys).length) (n:=2*N+1) rfl).symm y
  change pad P.hd z (P.lane j i) = y j i
  have hl : (P.lane j i).val < (P.xs++P.ys).length*(2*N+1) := by
    have hh := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hh
    exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hh
  simp only [pad,LinearMap.pi_apply,dite_eq_left hl,LinearMap.proj_apply]
  have he := reshape_eq (d:=(P.xs++P.ys).length) (n:=2*N+1) rfl z j i
  rw [show reshape rfl z = y from LinearEquiv.apply_symm_apply _ _] at he
  exact he.symm

theorem projected_lane (x : Fin m → E) (j : Fin (P.xs++P.ys).length) (i : Fin (2*N+1)) :
    P.project l s a x (toLex (P.shift l s a j,i)) = (P.act l x).2 (P.lane j i) := by
  change (Frame.change ((P.exitList l s a).get (P.shift l s a j)).R
    ((P.exitList l s a).get (P.shift l s a j)).det).symm
      (P.entry l s a (P.shift l s a j) (P.initial l x)) i = P.residual l (P.initial l x) (P.lane j i)
  rw [shift_piece,shift_entry,residual_at]
  rfl

def leftLane (j : Fin m) := j.val < P.xs.length*(2*N+1)

theorem left_lane (b : Fin (P.xs++P.ys).length) (i : Fin (2*N+1)) :
    P.leftLane (P.lane b i) ↔ b.val < P.xs.length := by
  change b.val*(2*N+1)+i.val < _ ↔ _
  constructor
  · intro h
    by_contra hh
    exact (not_le.mpr h) ((Nat.mul_le_mul_right _ (not_lt.mp hh)).trans (Nat.le_add_right ..))
  intro h
  have hm := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  omega

theorem previous (j : Fin m) (hj : P.leftLane j) :
    ∃ b i, P.lane b i = j := by
  exact P.active_lane j (lt_of_lt_of_le hj
    (Nat.mul_le_mul_right _ (by simp : P.xs.length ≤ (P.xs++P.ys).length)))

theorem earlier (b c : Fin (P.xs++P.ys).length) (i j : Fin (2*N+1))
    (h : P.lane b i < P.lane c j) :
    toLex (P.shift l s a b,i) < toLex (P.shift l s a c,j) := by
  change b.val*(2*N+1)+i.val < c.val*(2*N+1)+j.val at h
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy b c with hb | hb | hb
  · left
    change (P.shift l s a b).val < (P.shift l s a c).val
    simp only [shift]
    split <;> split <;> omega
  · subst c; exact Or.inr ⟨rfl,by change i.val < j.val; omega⟩
  have hm := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt (show c.val < b.val from hb))
  rw [Nat.succ_mul] at hm
  omega

theorem center_order (i : Fin (2*N+1)) :
    portOrder (P.exitList l s a) (toLex (P.center l s a,i)) = a.q i := by
  change ((P.exitList l s a).get (P.center l s a)).q i = _
  rw [center_piece]

theorem shift_order (b : Fin (P.xs++P.ys).length) (i : Fin (2*N+1)) :
    portOrder (P.exitList l s a) (toLex (P.shift l s a b,i)) =
      (D (P.lane b i)).orderAt s := by
  change ((P.exitList l s a).get (P.shift l s a b)).q i = _
  rw [shift_piece]
  rfl

theorem take_main (h : ℕ) (g : P.Move l s h a) (i : Fin (2*N+1)) (hi : h ≤ a.q i) :
    ∃ x ∈ active E (fun j : Fin m => (T j).orderAt s) h,
      First i ((Frame.change a.R a.det).symm (P.act l x).1) ∧
      ∀ j, P.leftLane j → (P.act l x).2 j = 0 := by
  have hr := g.exact_row.1.routed (P.project l s a)
    (fun x => by rw [probes,vecMul_transpose,LinearMap.toMatrix'_mulVec])
  obtain ⟨x,hx,hj,hz⟩ := hr (toLex (P.center l s a,i)) (hi.trans_eq (P.center_order l s a i).symm)
  refine ⟨x,hx,⟨(P.projected_main l s a x i).symm.trans hj,?_⟩,?_⟩
  · intro j hj
    rw [← P.projected_main l s a]
    exact hz _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,hj⟩))
  intro j hj
  obtain ⟨b,k,rfl⟩ := P.previous j hj
  rw [← P.projected_lane l s a]
  apply hz
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  have hb := (P.left_lane b k).mp hj
  change (P.shift l s a b).val < (P.center l s a).val
  simp [shift,center,hb]

theorem take_aux (h : ℕ) (g : P.Move l s h a) (j : Fin m)
    (hj : j.val < (P.xs++P.ys).length*(2*N+1)) (hj' : h ≤ (D j).orderAt s) :
    ∃ x ∈ active E (fun j : Fin m => (T j).orderAt s) h,
      First j (P.act l x).2 ∧ (¬ P.leftLane j → (P.act l x).1 = 0) := by
  obtain ⟨b,i,rfl⟩ := P.active_lane j hj
  have hr := g.exact_row.1.routed (P.project l s a)
    (fun x => by rw [probes,vecMul_transpose,LinearMap.toMatrix'_mulVec])
  obtain ⟨x,hx,hl,hz⟩ := hr (toLex (P.shift l s a b,i))
    (hj'.trans_eq (P.shift_order l s a b i).symm)
  refine ⟨x,hx,⟨(P.projected_lane l s a x b i).symm.trans hl,?_⟩,?_⟩
  · intro j hlt
    obtain ⟨c,k,rfl⟩ := P.active_lane j (lt_trans (show j.val < _ from hlt) hj)
    rw [← P.projected_lane l s a]
    exact hz _ (P.earlier l s a _ _ _ _ hlt)
  intro hn
  apply (Frame.change a.R a.det).symm.injective
  rw [map_zero]
  funext k
  rw [← P.projected_main l s a]
  apply hz
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  have hb : ¬ b.val < P.xs.length := mt (P.left_lane b i).mpr hn
  change (P.center l s a).val < (P.shift l s a b).val
  simp [shift,center,hb]
  omega

end Stage
end
end Erdos137.Scalar.Frame


namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] {m w k N : ℕ}
  {T D : ℕ → Request S C X} (L : ∀ i : Fin m, Lane E (T i) (D i) w k)
  (F : (Fin m → E) →ₗ[E] (Space E N × (Fin m → E)))

def earlyPort (y : Panel m k → E) (j : Fin m) := ((Lane.merge k).symm (fun i => y (j,i))).1
def latePort (y : Panel m k → E) (j : Fin m) := ((Lane.merge k).symm (fun i => y (j,i))).2

theorem read_early (x : Panel m k → E) (i : Fin m) :
    earlyPort (panelMap L F x).2 i = (startPorts L x i).1.1 :=
  congrArg Prod.fst ((Lane.merge k).symm_apply_apply
    ((startPorts L x i).1.1,(L i).backward ((accept k).symm ((F (live L x)).2 i,(startPorts L x i).2))))

theorem read_late (x : Panel m k → E) (i : Fin m) :
    latePort (panelMap L F x).2 i =
      (L i).backward ((accept k).symm ((F (live L x)).2 i,(startPorts L x i).2)) :=
  congrArg Prod.snd ((Lane.merge k).symm_apply_apply
    ((startPorts L x i).1.1,(L i).backward ((accept k).symm ((F (live L x)).2 i,(startPorts L x i).2))))

def packetOrder (T D : ℕ → Request S C X) (m w k : ℕ) (s : S ⊕ X) (z : Panel m k) :=
  Lane.inputOrder (T z.1) (D z.1) w k s z.2

theorem assemble (s : S ⊕ X) (h : ℕ) (x : Fin m → Fin (4*k+3) → E)
    (y : Fin m → Lane.Free E k)
    (hx : ∀ j : Fin m, x j ∈ active E (Lane.srcOrder (T j) w k s) h)
    (hy : ∀ j : Fin m, y j ∈ active E (Lane.freeOrder (D j) w k s) h) :
    ∃ z ∈ active E (packetOrder T D m w k s) h, ∀ j,
      startPorts L z j = (emit k ((L j).forward (x j)), y j) := by
  let z : Panel m k → E := fun a => (Lane.split k).symm (x a.1,y a.1) a.2
  refine ⟨z,?_,fun j => ?_⟩
  · rintro ⟨i,a⟩ hi
    exact Lane.join_input s h (x i) (y i) (hx i) (hy i) a hi
  change ((L j).forward.trans (emit k)).prodCongr (LinearEquiv.refl E (Lane.Free E k))
    (Lane.split k ((Lane.split k).symm (x j,y j))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem carry_all (s : S ⊕ X) (h : ℕ) (b : Fin m → E) (y : Fin m → Lane.Free E k)
    (hb : b ∈ active E (fun i : Fin m => (T i).sink.inlet s) h)
    (hy : ∀ j : Fin m, y j ∈ active E (Lane.freeOrder (D j) w k s) h) :
    ∃ z ∈ active E (packetOrder T D m w k s) h,
      (panelMap L F z).1 = (F b).1 ∧ (∀ j, earlyPort (panelMap L F z).2 j = 0) ∧
      ∀ j, latePort (panelMap L F z).2 j = (L j).backward ((accept k).symm ((F b).2 j,y j)) := by
  choose x hx he using fun i : Fin m => (L i).inlet s h (b i) (hb i)
  obtain ⟨z,hz,ha⟩ := assemble L s h x y hx hy
  have hb' : live L z = b := by
    funext i
    change (startPorts L z i).1.2 = _
    rw [ha,he]
  refine ⟨z,hz,?_,fun i => ?_,fun i => ?_⟩
  · change (F (live L z)).1 = _
    rw [hb']
  · rw [read_early,ha,he]
  rw [read_late,hb',ha]

theorem early_all (s : S ⊕ X) (h : ℕ) (i : Fin m) (j : Fin (4*k+2))
    (hj : h ≤ Lane.earlyOrder (T i) w k s j) :
    ∃ z ∈ active E (packetOrder T D m w k s) h,
      First j (earlyPort (panelMap L F z).2 i) ∧
      ∀ l, l ≠ i → earlyPort (panelMap L F z).2 l = 0 := by
  obtain ⟨a,ha,he⟩ := (L i).early s h j hj
  let x := fun l => if l = i then a else 0
  have hx (l : Fin m) : x l ∈ active E (Lane.srcOrder (T l) w k s) h := by
    by_cases hl : l = i
    · simpa [x,hl] using ha
    simp [x,hl]
  obtain ⟨z,hz,hp⟩ := assemble L s h x 0 hx (fun _ => Submodule.zero_mem _)
  refine ⟨z,hz,?_,fun l hl => ?_⟩
  · rw [read_early,hp]
    simpa [x] using he
  rw [read_early,hp]
  simp [x,hl]

namespace Cabinet
variable [NumberField E] {d : ℕ}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)}
    (P : Cabinet A T D B hb m d w k) (l : ℕ) (s : S ⊕ X) (h : ℕ)

theorem forward_aux (hh : 0 < h)
    (hg : ∀ u : S, s = .inl u → ∃ a, Nonempty (P.middle.Move l u h a))
    (j : Fin m) (c : E) (hc : (D j).sink.inlet s < h → c = 0) :
    ∃ b ∈ active E (fun i : Fin m => (T i).sink.inlet s) h,
      (P.middle.act l b).2 j = c ∧
      (∀ i, i < j → (P.middle.act l b).2 i = 0) ∧
      ((¬ P.middle.leftLane j ∨ s.isRight) → (P.middle.act l b).1 = 0) := by
  by_cases hz : c = 0
  · exact ⟨0,Submodule.zero_mem _,by simp [hz]⟩
  have ht := le_of_not_gt (mt hc hz)
  have hj : j.val < (P.middle.xs++P.middle.ys).length*(2*N+1) := by
    by_contra hn
    rw [P.unused_zero j (le_of_not_gt hn)] at ht
    omega
  cases s with
  | inr x => rw [external_zero] at ht; omega
  | inl u =>
    obtain ⟨a,⟨g⟩⟩ := hg u rfl
    obtain ⟨x,hx,⟨he,hi⟩,hm⟩ := P.middle.take_aux l u a h g j hj ht
    refine ⟨c • x,Submodule.smul_mem _ _ hx,?_,?_,?_⟩
    · simp [he]
    · intro i hlt
      simp [hi i hlt]
    · intro hs
      have hn : ¬ P.middle.leftLane j := by simpa using hs
      simp [hm hn]

theorem late_all (hh : 0 < h)
    (hg : ∀ u : S, s = .inl u → ∃ a, Nonempty (P.middle.Move l u h a))
    (i : Fin m) (j : Fin (2*k+1)) (hj : h ≤ Lane.lateOrder (D i) w k s j) :
    ∃ z ∈ active E (packetOrder T D m w k s) h,
      First j (latePort (P.action l z).2 i) ∧
      (∀ b, earlyPort (P.action l z).2 b = 0) ∧
      (∀ b, b < i → latePort (P.action l z).2 b = 0) ∧
      ((¬ P.middle.leftLane i ∨ s.isRight) → (P.action l z).1 = 0) := by
  obtain ⟨c,y,hc,hy,he⟩ := (P.lanes i).late s h j hj
  obtain ⟨b,hb,hm,hl,ht⟩ := P.forward_aux l s h hh hg i c hc
  let f := fun j => if j = i then y else 0
  have hf (j : Fin m) : f j ∈ active E (Lane.freeOrder (D j) w k s) h := by
    by_cases hj : j = i
    · simpa [f,hj] using hy
    simp [f,hj]
  obtain ⟨z,hz,h1,h2,h3⟩ := carry_all P.lanes (P.middle.act l) s h b f hb hf
  refine ⟨z,hz,?_,h2,?_,fun h => h1.trans (ht h)⟩
  · rw [action,h3,hm]
    simpa [f] using he
  intro l' hi
  rw [action,h3,hl l' hi]
  simp [f,hi.ne]

theorem main_all (u : S) (a : Piece E (2*N)) (g : P.middle.Move l u h a)
    (i : Fin (2*N+1)) (hi : h ≤ a.q i) :
    ∃ z ∈ active E (packetOrder T D m w k (.inl u)) h,
      First i ((Frame.change a.R a.det).symm (P.action l z).1) ∧
      (∀ b, earlyPort (P.action l z).2 b = 0) ∧
      ∀ b, P.middle.leftLane b → latePort (P.action l z).2 b = 0 := by
  obtain ⟨b,hb,he,hl⟩ := P.middle.take_main l u a h g i hi
  obtain ⟨z,hz,h1,h2,h3⟩ := carry_all P.lanes (P.middle.act l) (.inl u) h b 0 hb
    (fun _ => Submodule.zero_mem _)
  refine ⟨z,hz,?_,h2,?_⟩
  · rw [action,h1]
    exact he
  intro j hj
  rw [action,h3,hl j hj]
  simp

end Cabinet
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Finset OrderDual
open scoped Classical
noncomputable section
variable {I J M : Type}

abbrev Rank3 := ℕ ×ₗ (ℕ ×ₗ ℕ)

def key3 (a b c : ℕ) : Rank3 := toLex (a,toLex (b,c))

theorem key3_le (a b c d e f : ℕ) :
    key3 a b c ≤ key3 d e f ↔ a < d ∨ a = d ∧ (b < e ∨ b = e ∧ c ≤ f) := by
  unfold key3
  rw [Prod.Lex.toLex_le_toLex,Prod.Lex.toLex_le_toLex]

section Number
variable [Fintype J] (v : Option J → Rank3)

def sortKey (a : Option J) :=
  toLex (v a,Fintype.equivFin (Option J) a)

def numbering (a : Option J) : ℕ :=
  (univ.filter fun b => sortKey v a < sortKey v b).card

theorem numbering_rev {a b : Option J} (h : sortKey v a < sortKey v b) :
    numbering v b < numbering v a := by
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,lt_trans h (mem_filter.mp hj).2⟩,?_⟩
  intro hh
  exact (lt_irrefl (sortKey v b)) (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ b,h⟩))).2

theorem numbering_injective : Function.Injective (numbering v) := by
  intro a b he
  rcases lt_trichotomy (sortKey v a) (sortKey v b) with h|h|h
  · exact False.elim ((numbering_rev v h).ne' he)
  · exact (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) h)
  exact False.elim ((numbering_rev v h).ne he)

theorem numbering_le {a b : Option J} (h : numbering v b ≤ numbering v a) :
    v a ≤ v b := by
  have hu : sortKey v a ≤ sortKey v b := le_of_not_gt fun e => (not_lt.mpr h) (numbering_rev v e)
  exact Prod.Lex.monotone_fst _ _ hu
end Number

variable {s : ℕ} (o : Option J → ℕ)

def part : Fin s ⊕ J → Option J := Sum.elim (fun _ => none) some

def readKey (j : Fin s ⊕ J) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (toDual (o (part j)),Sum.elim Fin.val (fun _ => 0) j)

theorem readKey_inj (ho : Function.Injective o) : Function.Injective (readKey (s:=s) o) := by
  intro a b h
  have he : part a = part b := ho (congrArg (fun z => ofDual (ofLex z).1) h)
  have hh := congrArg (fun z => (ofLex z).2) h
  cases a <;> cases b <;> simp [part,readKey] at he hh ⊢
  · exact Fin.ext hh
  exact he

@[instance_reducible] def reading (ho : Function.Injective o) (s : ℕ) : LinearOrder (Fin s ⊕ J) :=
  LinearOrder.lift' (readKey o) (readKey_inj o ho)

theorem read_rev (ho : Function.Injective o) (a b : Fin s ⊕ J) :
    letI := reading o ho s
    a ≤ b → o (part b) ≤ o (part a) := by
  intro h
  exact Prod.Lex.monotone_fst _ _ (show readKey o a ≤ readKey o b from h)

theorem read_main (ho : Function.Injective o) (a b : Fin s) :
    letI := reading o ho s
    Sum.inl (β:=J) a < .inl b → a < b := by
  intro h
  change readKey o (Sum.inl a) < readKey o (Sum.inl b) at h
  rw [readKey,readKey,Prod.Lex.toLex_lt_toLex] at h
  exact (h.resolve_left (lt_irrefl _)).2

section Priority
variable {m : I → ℕ} {k : ℕ}
abbrev Whole (m : I → ℕ) (k : ℕ) := Σ i, Panel (m i) k

def priority (L : I → ℕ) : Option (Whole m k) → Rank3
  | none => key3 2 0 0
  | some ⟨i,a,b⟩ => key3 (if b.val < 4*k+2 then 0 else if a.val < L i then 1 else 3)
    a.val b.val

def front (a : Fin (4*k+2)) := joinFin (by omega : 4*k+2+(2*k+1)=6*k+3) (.inl a)
def rear (a : Fin (2*k+1)) := joinFin (by omega : 4*k+2+(2*k+1)=6*k+3) (.inr a)

theorem front_priority (L : I → ℕ) (i : I) (a : Fin (m i)) (b : Fin (4*k+2)) :
    priority (m:=m) (k:=k) L (some ⟨i,a,front b⟩) = key3 0 a.val b.val := by
  unfold priority front
  simp [joinFin,b.isLt]

theorem rear_priority (L : I → ℕ) (i : I) (a : Fin (m i)) (b : Fin (2*k+1)) :
    priority (m:=m) (k:=k) L (some ⟨i,a,rear b⟩) =
      key3 (if a.val < L i then 1 else 3) a.val (4*k+2+b.val) := by
  unfold priority rear
  simp [joinFin]

theorem front_rear (a : Fin (6*k+3)) : (∃ b, a = front (k:=k) b) ∨ (∃ b, a = rear (k:=k) b) := by
  obtain ⟨j,hj⟩ := (joinFin (by omega : 4*k+2+(2*k+1)=6*k+3)).surjective a
  cases j with
  | inl j => exact Or.inl ⟨j,hj.symm⟩
  | inr j => exact Or.inr ⟨j,hj.symm⟩

end Priority
end
end Erdos137.Scalar.Frame