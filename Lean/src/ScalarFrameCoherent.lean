import Mathlib.Data.Prod.Lex
import ScalarFrameCoordinate
import ScalarFrameWire
import ScalarFrameMain
import Mathlib.LinearAlgebra.Matrix.Block

/- S §9.4. Each positive level may use a different integral shear to
choose lifts. To obtain a single filtration, use each row at its
highest level. The common projection matrix then makes the change
between any two systems triangular with unit diagonal up to signs. -/
namespace Erdos137.Scalar.Frame
open NumberField Matrix Finset Module
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [LinearOrder J]
    {q : I → ℕ} {d : J → ℕ} {h : ℕ}

def Cutting (q : I → ℕ) (d : J → ℕ) (h : ℕ)
    (C : Matrix I J E) (x : Live d h → I → E) : Prop :=
  (∀ j, x j ∈ active E q h) ∧
  ∀ j k, k ≤ j.val → Signed ((x j ᵥ* C) k) (if k = j.val then 1 else 0)

def cutMatrix (e : Live d h ≃ Live q h) (x : Live d h → I → E) :
    Matrix (Live d h) (Live d h) E := Matrix.of (fun i j => x i (e j).val)

def minorMap (e : Live d h ≃ Live q h) (C : Matrix I J E) :
    Matrix (Live d h) (Live d h) E := Matrix.of (fun i j => C (e i).val j.val)

variable {C : Matrix I J E} {x y : Live d h → I → E}

theorem cut_read (e : Live d h ≃ Live q h) (hx : Cutting q d h C x) (i j : Live d h) :
    (cutMatrix e x * minorMap e C) i j = (x i ᵥ* C) j.val := by
  let f : I → E := fun z => x i z * C z j.val
  have hs : (∑ z : Live q h, f z.val) = ∑ z, f z := by
    rw [← sum_subtype (p:=fun z => h ≤ q z) (univ.filter (fun z => h ≤ q z))
      (fun z => by simp) f]
    apply sum_subset (filter_subset ..)
    intro z _ hz
    have hlt : q z < h := lt_of_not_ge (fun hh => hz (mem_filter.mpr ⟨mem_univ _,hh⟩))
    exact show x i z * C z j.val = 0 by rw [hx.1 i z hlt,zero_mul]
  rw [Matrix.mul_apply]
  exact (e.sum_comp (fun z => f z.val)).trans hs

theorem cut_det_mul (e : Live d h ≃ Live q h) (hx : Cutting q d h C x) :
    (cutMatrix e x).det ^ 2 * (minorMap e C).det ^ 2 = 1 := by
  let M := cutMatrix e x * minorMap e C
  have ht : M.IsUpperTriangular := by
    intro i j hij
    have hj : j.val < i.val := hij
    have he := hx.2 i j.val hj.le
    rw [ite_eq_right hj.ne] at he
    exact (cut_read e hx i j).trans (he.zero.mpr rfl)
  have hd (i : Live d h) : M i i ^ 2 = 1 := by
    have he := hx.2 i i.val le_rfl
    rw [ite_eq_left rfl,← cut_read e hx i i] at he
    rcases he with he|he <;> simp [M,he]
  rw [← mul_pow,← det_mul,det_of_isUpperTriangular ht,← Finset.prod_pow]
  exact prod_eq_one (fun i _ => hd i)

theorem cut_det_sq (e : Live d h ≃ Live q h)
    (hx : Cutting q d h C x) (hy : Cutting q d h C y) :
    (cutMatrix e x).det ^ 2 = (cutMatrix e y).det ^ 2 := by
  have hh := cut_det_mul e hx
  have hi := cut_det_mul e hy
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hh) (hh.trans hi.symm)

theorem cut_fee [NumberField E] (v : InfinitePlace E) (e : Live d h ≃ Live q h)
    (hx : Cutting q d h C x) (hy : Cutting q d h C y) :
    Real.log ‖v.embedding (cutMatrix e x).det‖ = Real.log ‖v.embedding (cutMatrix e y).det‖ := by
  have hr : ‖v.embedding (cutMatrix e x).det‖ ^ 2 = ‖v.embedding (cutMatrix e y).det‖ ^ 2 := by
    rw [← norm_pow,← norm_pow,← map_pow,← map_pow,cut_det_sq e hx hy]
  exact congrArg Real.log ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr)

def commonLift (d : J → ℕ) (f : ∀ b, Live d b → I → E) (j : J) :=
  f (d j) ⟨j,le_rfl⟩

omit [Fintype J] in
theorem common_cut (f : ∀ b, Live d b → I → E)
    (hf : ∀ b, 0 < b → Cutting q d b C (f b)) (hh : 0 < h) :
    Cutting q d h C (fun j => commonLift d f j.val) := by
  constructor
  · intro j i hi
    exact (hf _ (hh.trans_le j.property)).1 ⟨j.val,le_rfl⟩ i (hi.trans_le j.property)
  intro j k hk
  exact (hf _ (hh.trans_le j.property)).2 ⟨j.val,le_rfl⟩ k hk

theorem common_fee [NumberField E] (v : InfinitePlace E)
    (f : ∀ b, Live d b → I → E) (hf : ∀ b, 0 < b → Cutting q d b C (f b))
    (hh : 0 < h) (e : Live d h ≃ Live q h) :
    Real.log ‖v.embedding (cutMatrix e (fun j => commonLift d f j.val)).det‖ =
      Real.log ‖v.embedding (cutMatrix e (f h)).det‖ :=
  cut_fee v e (common_cut f hf hh) (hf h hh)

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Matrix Finset Module Sink
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [LinearOrder J]
    {q : I → ℕ} {d : J → ℕ} {h : ℕ} {C : Matrix I J E}

def ExactCut (q : I → ℕ) (d : J → ℕ) (h : ℕ) (C : Matrix I J E)
    (x : Live d h → I → E) (a : E) : Prop :=
  Cutting q d h C x ∧ ∃ e : Live d h ≃ Live q h, (cutMatrix e x).det ^ 2 = a

theorem exact_common (a : ℕ → E)
    (hcut : ∀ b, 0 < b → ∃ x, ExactCut q d b C x (a b)) :
    ∃ y : J → I → E, ∀ b, 0 < b → ExactCut q d b C (fun i => y i.val) (a b) := by
  classical
  let f (b : ℕ) : Live d b → I → E :=
    if hb : 0 < b then Classical.choose (hcut b hb) else 0
  have hf (b : ℕ) (hb : 0 < b) : ExactCut q d b C (f b) (a b) := by
    rw [show f b = Classical.choose (hcut b hb) by simp [f,hb]]
    exact Classical.choose_spec (hcut b hb)
  refine ⟨commonLift d f,fun b hb => ?_⟩
  have hc := common_cut f (fun j hj => (hf j hj).1) hb
  obtain ⟨hy,e,hd⟩ := hf b hb
  exact ⟨hc,e,(cut_det_sq e hc hy).trans hd⟩

private theorem live_det_base (R : Module.End E (active E q h)) :
    (liveMatrix R).det = LinearMap.det R := by
  rw [liveMatrix,LinearMap.det_toMatrix',liftLive,transport_det]

private theorem live_det_d (R : Module.End E (active E q h)) (δ : DecidableEq (Live q h)) :
    @Matrix.det _ δ _ _ _ (liveMatrix R) = LinearMap.det R := by
  refine Eq.trans ?_ (live_det_base R)
  congr 1
  all_goals exact Subsingleton.elim _ _

variable [DecidableEq I]

def livePoint (E : Type) [Field E] (q : I → ℕ) (h : ℕ) (i : Live q h) :
    active E q h :=
  ⟨Pi.single i.val 1,fun j hj => Pi.single_eq_of_ne
    (show j ≠ i.val from fun e => (not_le.mpr hj) (e.symm ▸ i.property)) _⟩

omit [Fintype I] in
theorem livePoint_read (i : Live q h) :
    readLive E q h (livePoint E q h i) = Pi.single i 1 := by
  funext j
  change (Pi.single i.val (1:E) : I → E) j.val = _
  by_cases he : j = i
  · simp [he]
  rw [Pi.single_eq_of_ne (show j.val ≠ i.val from fun eq => he (Subtype.ext eq)),
    Pi.single_eq_of_ne he]

theorem cut_live (e : Live d h ≃ Live q h) (R : Module.End E (active E q h))
    (hr : LinearMap.det R ^ 2 = 1) :
    (cutMatrix e (fun j => (R (livePoint E q h (e j))).val)).det ^ 2 = 1 := by
  have he : cutMatrix e (fun j => (R (livePoint E q h (e j))).val) =
      ((liveMatrix R)ᵀ).submatrix e e := by
    ext i j
    have H := congrFun (liveMatrix_act R (livePoint E q h (e i))) (e j)
    rw [livePoint_read,mulVec_single_one] at H
    exact H.symm
  rw [he,det_submatrix_equiv_self,det_transpose]
  exact (congrArg (fun z : E => z^2) (live_det_d R inferInstance)).trans hr

def runRows {m n : ℕ} (g : (Fin m → E) ≃ₗ[E] (Fin n → E)) :
    Matrix (Fin m) (Fin n) E := (LinearMap.toMatrix' g.toLinearMap)ᵀ

theorem run_rows {m n : ℕ} (g : (Fin m → E) ≃ₗ[E] (Fin n → E)) (x : Fin m → E) :
    x ᵥ* runRows g = g x := by
  rw [runRows,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Sink.Wired
open Erdos137.Scalar.Frame Module Matrix Chain
open scoped Classical
noncomputable section
variable {E S : Type} [Field E] {n d m : ℕ} {xs ys : List (S → ℕ)}
    (C : Wired E S xs ys d) (hi : xs.length = n) (ho : ys.length = m)

private theorem if_top_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then ⊤ else ⊥ : Submodule E E) = (if q then ⊤ else ⊥ : Submodule E E)) : p ↔ q := by
  constructor
  · intro hp
    by_contra hq
    rw [ite_eq_left hp,ite_eq_right hq] at h
    exact top_ne_bot h
  intro hq
  by_contra hp
  rw [ite_eq_right hp,ite_eq_left hq] at h
  exact top_ne_bot h.symm

set_option maxHeartbeats 800000 in
theorem wire_cut (s : S) (h : ℕ) :
    ∃ x, ExactCut (rowOrder xs hi s) (rowOrder ys ho s) h
      (runRows (C.toCircuit.run hi ho)) x 1 := by
  obtain ⟨cs,R,hc,hp,hd,hl⟩ := C.wire_lift hi ho s h
  let ins := xs.map (fun p => scalar E p (s,h))
  let outs := ys.map (fun p => scalar E p (s,h))
  have ha : C.a.length = ins.length := C.toCircuit.card.trans (List.length_map _).symm
  obtain ⟨e,he⟩ := zip_match hc ha hp
  have hy : outs.length = m := (List.length_map _).trans ho
  have hx : ins.length = n := (List.length_map _).trans hi
  let f : Fin m ≃ Fin n := (finCongr hy.symm).trans (e.trans (finCongr hx))
  have ha' (j : Fin m) :
      h ≤ rowOrder ys ho s j ↔ h ≤ rowOrder xs hi s (f j) := by
    have h1 := (he (Fin.cast hy.symm j)).2
    simp only [ins,List.get_eq_getElem,List.getElem_map] at h1
    change (if h ≤ rowOrder ys ho s j then ⊤ else ⊥ : Submodule E E) =
      (if h ≤ rowOrder xs hi s (f j) then ⊤ else ⊥ : Submodule E E) at h1
    exact if_top_iff h1
  let g : Live (rowOrder ys ho s) h ≃ Live (rowOrder xs hi s) h :=
    Equiv.subtypeEquiv f ha'
  have hlen : cs.length = m := hc.trans hy
  have hval (x : Fin n → E) :
      vals cs (C.toCircuit.openInput hi x) = List.ofFn (fun j => x (f j)) := by
    apply List.ext_getElem
    · simp [vals,hlen]
    intro j hj hj'
    have hjm : j < m := by simpa using hj'
    have h1 := (he (Fin.cast hy.symm ⟨j,hjm⟩)).1
    simp only [vals,List.getElem_map,List.getElem_ofFn]
    change cs.get (Fin.cast hc.symm (Fin.cast hy.symm ⟨j,hjm⟩)) (C.toCircuit.openInput hi x) = _
    rw [h1,C.toCircuit.openInput_eq]
    rfl
  refine ⟨fun j => (R (livePoint E _ _ (g j))).val,⟨fun j => (R _).property,?_⟩,g,cut_live g R hd⟩
  intro j k hk
  let x := livePoint E _ _ (g j)
  have H := hl x
  rw [hval] at H
  have hv (i : Fin m) : x.val (f i) = if i = j.val then 1 else 0 := by
    change (Pi.single (f j.val) (1:E) : Fin n → E) (f i) = _
    by_cases he' : i = j.val
    · simp [he']
    rw [ite_eq_right he',Pi.single_eq_of_ne (fun w => he' (f.injective w))]
  have hs := H.at_block k.val (by simp) (by simp)
    (fun i hi' => by
      rw [List.getElem_ofFn,hv,ite_eq_right]
      exact fun he' => (not_lt.mpr hk) (he' ▸ (show (⟨i,by omega⟩ : Fin m) < k from hi')))
  rw [List.getElem_ofFn,List.getElem_ofFn,hv] at hs
  rw [run_rows]
  exact hs

theorem common_wire (s : S) :
    ∃ y : Fin m → Fin n → E, ∀ h, 0 < h →
      ExactCut (rowOrder xs hi s) (rowOrder ys ho s) h (runRows (C.toCircuit.run hi ho))
        (fun i => y i.val) 1 :=
  exact_common (fun _ => 1) (fun h _ => C.wire_cut hi ho s h)

end
end Erdos137.Scalar.Sink.Wired

namespace Erdos137.Scalar.Frame.Cabinet
open NumberField Sink Setting
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] [NumberField E] {N d m w k : ℕ}
  {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
  {A : Chain E (Space E N) (S × ℕ)} {T D : ℕ → Request S C X}
  (P : Cabinet A T D B hb m d w k)

theorem external_zero (R : Request S C X) (x : X) :
    R.sink.inlet (.inr x) = 0 := congrFun R.zero x

theorem unused_zero (j : ℕ) (hj : (P.middle.xs ++ P.middle.ys).length*(2*N+1) ≤ j)
    (s : S ⊕ X) : (D j).sink.inlet s = 0 := by
  cases s with
  | inl s => exact P.sinks.zero j hj s
  | inr x => exact external_zero _ x

omit [NumberField E] in
theorem external_active (R : ℕ → Request S C X) (x : X) (h : ℕ) (hh : 0 < h) :
    active E (fun j : Fin m => (R j).sink.inlet (.inr x)) h = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  exact (Submodule.mem_bot E).mpr (funext fun j => ha j (by simpa only [external_zero] using hh))

end
end Erdos137.Scalar.Frame.Cabinet


namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Field E] [Fintype I] [LinearOrder I] {J : I → Type}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

def sigmaSlice (J : I → Type) (i : I) : J i ≃ {x : Σ i, J i // x.1 = i} where
  toFun j := ⟨⟨i,j⟩,rfl⟩
  invFun z := z.property ▸ z.val.2
  left_inv _ := rfl
  right_inv z := by rcases z with ⟨⟨a,b⟩,h⟩; change a = i at h; subst a; rfl

theorem sigma_blocks_det (M : ∀ i, Matrix (J i) (J i) E) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (sigmaSlice J i)]
  congr 1
  ext j k
  exact Matrix.blockDiagonal'_apply_eq M i j k

namespace Match
variable {U : Type} {n h : ℕ} {a b : List (Piece E n)} {us cs : List U}
  (t : Match a b h us cs)

abbrev Block (i : Fin b.length) := Live (a.get (t.e i)).q h
abbrev Grid := Σ i, t.Block i

def change : Matrix t.Grid t.Grid E :=
  Matrix.blockDiagonal' (fun i => (t.M i).M)

theorem det_change : t.change.det = ∏ i, (t.M i).M.det :=
  sigma_blocks_det _

theorem change_at (i j : Fin b.length) (k : t.Block i) :
    (∑ x : t.Block j, t.change ⟨i,k⟩ ⟨j,x⟩ • (a.get (t.e j)).vectors h x) =
      if j = i then (b.get i).vectors h ((t.M i).e k) else 0 := by
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    simp_rw [change,Matrix.blockDiagonal'_apply_eq]
    exact (t.M i).change k
  rw [ite_eq_right hj]
  exact sum_eq_zero fun x _ => by
    rw [change,Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj),zero_smul]

end Match

namespace Stage.Move
open Sink Setting
variable {S C X : Type} [NumberField E] {N m d : ℕ} {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)} {P : Stage A T D B hb m d}
    {l h : ℕ} {s : S} {a : Piece E (2*N)} (g : P.Move l s h a)

def splitSigma {I J : Type} (f : I → J → ℕ) (h : ℕ) :
    (Σ i, Live (f i) h) ≃ Live (fun t : I × J => f t.1 t.2) h where
  toFun x := ⟨(x.1,x.2.val),x.2.property⟩
  invFun y := ⟨y.val.1,y.val.2,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def radix : (Fin (P.exitList l s a).length × Fin (2*N+1)) ≃ Fin m :=
  ((g.pair.e.trans (finCongr (show (pieces P.first l s).length = P.ts.length by
    simp [pieces]))).prodCongr (Equiv.refl _)).trans (finProdFinEquiv.trans (finCongr P.ht))

theorem radix_eq (i : Fin (P.exitList l s a).length) (j : Fin (2*N+1)) :
    (g.radix (i,j)).val = (g.pair.e i).val*(2*N+1)+j.val := by
  simp [radix,finProdFinEquiv,Nat.mul_comm,add_comm]

theorem radix_order (i : Fin (P.exitList l s a).length) (j : Fin (2*N+1)) :
    ((pieces P.first l s).get (g.pair.e i)).q j = (T (g.radix (i,j))).orderAt s := by
  rw [radix_eq]
  simp [pieces,rackPiece]

def activeOrder : g.pair.Grid ≃ Live (fun i : Fin m => (T i).orderAt s) h :=
  (splitSigma (fun i => ((pieces P.first l s).get (g.pair.e i)).q) h).trans
    (Equiv.subtypeEquiv g.radix fun x => by
      change h ≤ ((pieces P.first l s).get (g.pair.e x.1)).q x.2 ↔ h ≤ (T (g.radix x)).orderAt s
      rw [g.radix_order])

def entryRow (z : g.pair.Grid) : active E (fun i : Fin m => (T i).orderAt s) h :=
  (readLive E _ _).symm (fun y => g.pair.change z (g.activeOrder.symm y))

theorem entry_live (z y : g.pair.Grid) :
    (g.entryRow z).val (g.activeOrder y).val = g.pair.change z y := by
  change readLive E _ _ (g.entryRow z) (g.activeOrder y) = _
  rw [entryRow,LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem projected (x : Fin m → E) (i : Fin (P.exitList l s a).length) :
    g.cs.get (Fin.cast g.pair.hc.symm i) (P.initial l x) =
      (fun j => x (g.radix (i,j))) ᵥ* ((pieces P.first l s).get (g.pair.e i)).R := by
  have ht : (pieces P.first l s).length = P.ts.length := by simp [pieces]
  let u := Fin.cast ht (g.pair.e i)
  rw [g.pair.align]
  have he : P.built.inputs.table (P.initial l x) = rackMap P.first l (reshape P.ht x) :=
    P.built.inputs.table.apply_symm_apply _
  change P.built.inputs.table (P.initial l x) u = _
  rw [he]
  change reshape P.ht x u ᵥ* ((P.first u).R l) = _
  have hv : ((pieces P.first l s).get (g.pair.e i)).R = (P.first u).R l := by
    simp only [pieces,List.get_eq_getElem,List.getElem_ofFn,rackPiece]
    rfl
  rw [hv]
  rfl

theorem projected_entry (z : g.pair.Grid) (i : Fin (P.exitList l s a).length) :
    g.cs.get (Fin.cast g.pair.hc.symm i) (P.initial l (g.entryRow z).val) =
      if i = z.1 then ((P.exitList l s a).get z.1).vectors h ((g.pair.M z.1).e z.2)
      else 0 := by
  rw [g.projected,vecMul_eq_sum,← g.pair.change_at z.1 i z.2]
  let p := (pieces P.first l s).get (g.pair.e i)
  let f (j : Fin (2*N+1)) := (g.entryRow z).val (g.radix (i,j)) • p.R j
  have he : (∑ j, f j) = ∑ j : Live p.q h, f j.val := by
    rw [← sum_subtype (p:=fun j => h ≤ p.q j) (univ.filter (fun j => h ≤ p.q j))
      (fun j => by simp) f]
    symm
    apply sum_subset (filter_subset ..)
    intro j _ hj
    have ht : (T (g.radix (i,j))).orderAt s < h := by
      rw [← g.radix_order]
      exact lt_of_not_ge fun hu => hj (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact show (g.entryRow z).val (g.radix (i,j)) • p.R j = 0 by
      rw [(g.entryRow z).property _ ht,zero_smul]
  exact he.trans (sum_congr rfl fun j _ =>
    congrArg (fun c : E => c • p.R j.val) (g.entry_live z ⟨i,j⟩))

def gridLift (e : g.pair.Grid ≃ Live (fun i : Fin m => (T i).orderAt s) h) :
    Matrix g.pair.Grid g.pair.Grid E :=
  g.pair.change * ((liveMatrix g.R)ᵀ).submatrix e e

omit [NumberField E] in
private theorem det_onLive {I : Type} [Fintype I] [DecidableEq I] {q : I → ℕ}
    (R : Module.End E (active E q h)) : (liveMatrix R).det = LinearMap.det R := by
  exact live_det_d R inferInstance

theorem grid_det (e : g.pair.Grid ≃ Live (fun i : Fin m => (T i).orderAt s) h) :
    (g.gridLift e).det = g.factor := by
  rw [gridLift,det_mul,det_submatrix_equiv_self,det_transpose,g.pair.det_change,
    mul_comm]
  exact congrArg (fun v => v * ∏ i, (g.pair.M i).M.det) (det_onLive g.R)

theorem grid_at (z y : g.pair.Grid) :
    g.gridLift g.activeOrder z y = (g.R (g.entryRow z)).val (g.activeOrder y).val := by
  have he := congrFun (liveMatrix_act g.R (g.entryRow z)) (g.activeOrder y)
  rw [mulVec,dotProduct,← Equiv.sum_comp g.activeOrder] at he
  rw [gridLift,Matrix.mul_apply]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  rw [submatrix_apply,transpose_apply,← g.entry_live z j,mul_comm]
  rfl

theorem arity : (P.fs ++ A.read :: P.gs).length = (P.exitList l s a).length := by
  let v := pieces P.rest l s
  have h := congrArg List.length (List.take_append_drop P.xs.length v)
  have hc : v.length = (P.xs++P.ys).length := by simp [v,pieces]
  rw [List.length_append,hc] at h
  have hl := P.len
  rw [List.length_append] at hl
  change _ = (v.take P.xs.length ++ a :: v.drop P.xs.length).length
  simp only [List.length_append,List.length_cons]
  omega

theorem grid_lead (z : g.pair.Grid) (j : Fin (P.exitList l s a).length) (hj : j ≤ z.1) :
    Signed ((P.fs ++ A.read :: P.gs).get (Fin.cast (arity (P:=P) (a:=a) (s:=s) (l:=l)).symm j)
      (P.initial l (g.R (g.entryRow z)).val))
      (if j = z.1 then ((P.exitList l s a).get z.1).vectors h ((g.pair.M z.1).e z.2)
      else 0) := by
  let xs := P.fs ++ A.read :: P.gs
  have h1 : xs.length = (P.exitList l s a).length := arity
  let y := P.initial l (g.entryRow z).val
  have hzero (i : ℕ) (hi : i < j.val) : (g.cs[i]'(by rw [g.pair.hc]; omega)) y = 0 := by
    let k : Fin (P.exitList l s a).length := ⟨i,hi.trans j.isLt⟩
    have hk : k < z.1 := lt_of_lt_of_le (show k < j from hi) hj
    exact (g.projected_entry z k).trans (ite_eq_right hk.ne)
  have hv := (g.lead (g.entryRow z)).at_block j.val
    (by rw [Chain.vals,List.length_map,h1]; exact j.isLt)
    (by rw [Chain.vals,List.length_map,g.pair.hc]; exact j.isLt)
    (by intro i hi; simp only [Chain.vals,List.getElem_map]; exact hzero i hi)
  rw [← g.projected_entry z j]
  simp only [Chain.vals,List.getElem_map] at hv
  exact hv

end Stage.Move
end
end Erdos137.Scalar.Frame


/- S §C1 and §8.6. The final two families have empty clouds, with
the identity rows ensuring spanning even for an empty input set. -/
namespace Erdos137.Scalar.Frame
open NumberField Module Finset
open scoped Classical
noncomputable section
variable {E J N : Type} [Field E] [NumberField E]

abbrev GraphIndex (J N : Type) := J ⊕ (N ⊕ N)

def graphOrder (o : J → ℕ) : GraphIndex J N → ℕ
  | .inl j => o j
  | .inr _ => 0

def layer (R : J → N → E) (o : J → ℕ) (h : ℕ) :=
  Submodule.span E (Set.range (fun i : Live o h => R i.val))

def graphActive (o : J → ℕ) (N : Type) (h : ℕ) (hh : 0 < h) :
    Live o h ≃ Live (graphOrder (N:=N) o) h where
  toFun i := ⟨.inl i.val,i.property⟩
  invFun
    | ⟨.inl i,hi⟩ => ⟨i,hi⟩
    | ⟨.inr _,hi⟩ => (not_le.mpr hh hi).elim
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨i,hi⟩
    cases i with
    | inl _ => rfl
    | inr _ => exact (not_le.mpr hh hi).elim

variable [DecidableEq N]
  (R : J → N → E) (z : J → ℕ) (A : N → N → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j))

def graphRows : GraphIndex J N → N → 𝓞 E
  | .inl i, j => ⟨(z i:E)*R i j,hi i j⟩
  | .inr (.inl i), j => A i j
  | .inr (.inr i), j => if i = j then 1 else 0

def graphField (i : GraphIndex J N) (j : N) : E := graphRows R z A hi i j

omit [NumberField E] in
theorem graph_primary (i : J) : graphField R z A hi (.inl i) = (z i:E) • R i := rfl

omit [NumberField E] in
theorem graph_aux (i : N) : graphField R z A hi (.inr (.inl i)) = fun j => (A i j:E) := rfl

omit [NumberField E] in
theorem graph_identity (i : N) : graphField R z A hi (.inr (.inr i)) = Pi.single i (1:E) := by
  funext j
  by_cases h : i = j <;> simp [graphField,graphRows,h,eq_comm]

omit [NumberField E] in
theorem graph_span [Fintype N] :
    Submodule.span E (Set.range (graphField R z A hi)) = ⊤ := by
  refine top_unique ?_
  rw [← (Pi.basisFun E N).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨.inr (.inr j),(graph_identity R z A hi j).trans (Pi.basisFun_apply _ _ _).symm⟩

variable (o : J → ℕ) (h : ℕ) (hz : ∀ i, 0 < z i) (hh : 0 < h)

include hz hh in
theorem graph_independent (hr : LinearIndependent E (fun i : Live o h => R i.val)) :
    LinearIndependent E (fun i : Live (graphOrder (N:=N) o) h => graphField R z A hi i.val) := by
  let e := graphActive o N h hh
  let c : Live o h → Eˣ := fun i => Units.mk0 (z i.val:E) (Nat.cast_ne_zero.mpr (hz i.val).ne')
  have hw := (hr.units_smul c).comp e.symm e.symm.injective
  convert hw using 1
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

include hz hh in
theorem graph_layer : layer (graphField R z A hi) (graphOrder o) h = layer R o h := by
  let e := graphActive o N h hh
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact Submodule.smul_mem _ (z i.val:E)
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hn : (z i.val:E) ≠ 0 := Nat.cast_ne_zero.mpr (hz i.val).ne'
    have he : graphField R z A hi (e i).val = (z i.val:E) • R i.val := rfl
    have hv : graphField R z A hi (e i).val ∈
        layer (graphField R z A hi) (graphOrder o) h :=
      Submodule.subset_span (Set.mem_range_self (e i))
    change R i.val ∈ layer (graphField R z A hi) (graphOrder o) h
    simpa only [he,inv_smul_smul₀ hn] using
      Submodule.smul_mem _ (z i.val:E)⁻¹ hv

omit [NumberField E] [DecidableEq N] in
theorem layer_rank [Fintype J] (hr : LinearIndependent E (fun i : Live o h => R i.val)) :
    finrank E (layer R o h) = Fintype.card (Live o h) := finrank_span_eq_card hr

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Module Finset
open scoped Classical
noncomputable section
variable {E J V : Type} [Field E] [AddCommGroup V] [Module E V]
  [LinearOrder J] [Fintype J]

/-- Blocks are read by the first nonzero probe, so the associated
increasing flag is traversed in reverse order. -/
def kernelHead (w : J → V →ₗ[E] E) (A : J → Prop) : Submodule E V where
  carrier := {x | ∀ j, A j → w j x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy j hj => by rw [map_add,hx j hj,hy j hj,add_zero]
  smul_mem' := fun c _ hx j hj => by rw [map_smul,hx j hj,smul_zero]

def HasLeaders (w : J → V →ₗ[E] E) (f : J → V) : Prop :=
  (∀ j, w j (f j) ≠ 0) ∧ ∀ j k, k < j → w k (f j) = 0

variable {w : J → V →ₗ[E] E} {f : J → V}

theorem HasLeaders.clear (hf : HasLeaders w f) (A : J → Prop)
    (g : J → E) (hx : (∑ j, g j • f j) ∈ kernelHead w A)
    (ha : ∀ i j, i ≤ j → A j → A i) : ∀ i, A i → g i = 0 := by
  intro i hi
  by_contra hne
  let s := univ.filter (fun k => g k ≠ 0)
  have hsi : i ∈ s := mem_filter.mpr ⟨mem_univ _,hne⟩
  have hs : s.Nonempty := ⟨i,hsi⟩
  let j := s.min' hs
  have hj : g j ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
  have hz := hx j (ha j i (s.min'_le _ hsi) hi)
  rw [map_sum,sum_eq_single j] at hz
  · rw [map_smul,smul_eq_mul] at hz
    exact (mul_ne_zero hj (hf.1 j)) hz
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hzero : g k = 0 := by
        by_contra h
        exact not_le.mpr hk (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [hzero,zero_smul,map_zero]
    rw [map_smul,hf.2 _ _ hk,smul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem HasLeaders.independent (hf : HasLeaders w f) : LinearIndependent E f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  exact hf.clear (fun _ => True) g (by rw [hg]; exact Submodule.zero_mem _)
    (fun _ _ _ _ => trivial) i trivial

theorem HasLeaders.span (hf : HasLeaders w f) (A : J → Prop)
    (ha : ∀ i j, i ≤ j → A j → A i) :
    Submodule.span E (Set.range f) ⊓ kernelHead w A =
      Submodule.span E (Set.range fun j : {j // ¬ A j} => f j.val) := by
  apply le_antisymm
  · rintro v ⟨hv,hz⟩
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
    have hg := hf.clear A g hz ha
    apply Submodule.sum_mem
    intro j _
    by_cases hj : A j
    · rw [hg j hj,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Submodule.subset_span (Set.mem_range_self _),fun i hi => ?_⟩
    exact hf.2 _ _ (lt_of_not_ge fun h => j.property (ha _ _ h hi))

theorem HasLeaders.rank (hf : HasLeaders w f) (A : J → Prop)
    (ha : ∀ i j, i ≤ j → A j → A i) :
    finrank E (↥(Submodule.span E (Set.range f) ⊓ kernelHead w A)) =
      Fintype.card {j // ¬ A j} := by
  rw [hf.span A ha]
  exact finrank_span_eq_card (hf.independent.comp Subtype.val (Subtype.val_injective))

end
end Erdos137.Scalar.Frame


/- S §9.4, single lifts on every positive level of the middle map. -/
namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Chain
open scoped Classical
noncomputable section
variable {E : Type} [Field E] {n : ℕ}

abbrev Port (a : List (Piece E n)) := Fin a.length ×ₗ Fin (n+1)
def portOrder (a : List (Piece E n)) (j : Port a) :=
  (a.get (ofLex j).1).q (ofLex j).2

namespace Match
variable {U : Type} {h : ℕ} {a b : List (Piece E n)} {us cs : List U}
    (t : Match a b h us cs)

def orderRows : t.Grid ≃ Live (portOrder b) h where
  toFun z := ⟨toLex (z.1,((t.M z.1).e z.2).val),((t.M z.1).e z.2).property⟩
  invFun j := ⟨(ofLex j.val).1,
    (t.M (ofLex j.val).1).e.symm ⟨(ofLex j.val).2,j.property⟩⟩
  left_inv := by
    rintro ⟨i,k⟩
    change (⟨i,(t.M i).e.symm ((t.M i).e k)⟩ : t.Grid) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨j,hj⟩
    let i := (ofLex j).1
    let k : Live (b.get i).q h := ⟨(ofLex j).2,hj⟩
    apply Subtype.ext
    change toLex (i,((t.M i).e ((t.M i).e.symm k)).val) = _
    rw [Equiv.apply_symm_apply]
    rfl

end Match

namespace Piece
variable (a : Piece E n)

theorem decode (i : Fin (n+1)) :
    (Frame.change a.R a.det).symm (a.R i) = Pi.single i (1:E) := by
  apply (Frame.change a.R a.det).symm_apply_eq.mpr
  exact (Matrix.single_one_vecMul _ _).symm

end Piece

namespace Stage
variable [NumberField E] {S C X : Type} {N m d : ℕ} {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)} (P : Stage A T D B hb m d)
    (l : ℕ) (s : S) (a : Piece E (2*N))

def entry (i : Fin (P.exitList l s a).length) : A.U →ₗ[E] Space E N :=
  (P.fs ++ A.read :: P.gs).get (Fin.cast (Move.arity (P:=P) (a:=a) (s:=s) (l:=l)).symm i)

def project : (Fin m → E) →ₗ[E] (Port (P.exitList l s a) → E) :=
  LinearMap.pi (fun j =>
    let u := (ofLex j).1
    let p := (P.exitList l s a).get u
    (LinearMap.proj (ofLex j).2).comp ((Frame.change p.R p.det).symm.toLinearMap.comp
      ((P.entry l s a u).comp (P.initial l).toLinearMap)))

def probes := (LinearMap.toMatrix' (P.project l s a))ᵀ

theorem probes_apply (x : Fin m → E) (j : Port (P.exitList l s a)) :
    (x ᵥ* P.probes l s a) j =
      let i := (ofLex j).1
      let p := (P.exitList l s a).get i
      (Frame.change p.R p.det).symm (P.entry l s a i (P.initial l x)) (ofLex j).2 := by
  rw [probes,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

namespace Move
variable {P l s a} {h : ℕ} (g : P.Move l s h a)

def row (j : Live (portOrder (P.exitList l s a)) h) :=
  (g.R (g.entryRow (g.pair.orderRows.symm j))).val

theorem row_lead (z : g.pair.Grid) (k : Port (P.exitList l s a)) (hk : k ≤ (g.pair.orderRows z).val) :
    Signed ((g.row (g.pair.orderRows z) ᵥ* P.probes l s a) k)
      (if k = (g.pair.orderRows z).val then 1 else 0) := by
  rw [row, Equiv.symm_apply_apply, P.probes_apply]
  let i := (ofLex k).1
  let j := (ofLex k).2
  let y := (g.pair.M z.1).e z.2
  have hi : i ≤ z.1 := Prod.Lex.monotone_fst _ _ hk
  have hs := g.grid_lead z i hi
  have he : ((Frame.change ((P.exitList l s a).get i).R
      ((P.exitList l s a).get i).det).symm
        (if i = z.1 then ((P.exitList l s a).get z.1).vectors h y else 0)) j =
      if k = (g.pair.orderRows z).val then 1 else 0 := by
    change _ = if toLex (i,j) = toLex (z.1,y.val) then 1 else 0
    generalize i = i'
    by_cases hh : i' = z.1
    · subst i'
      rw [ite_eq_left rfl,Piece.vectors,Piece.decode]
      simp [Pi.single_apply]
    simp [hh]
  dsimp only
  rw [← he]
  rcases hs with hs | hs
  · exact Or.inl (by unfold entry; rw [hs])
  · exact Or.inr (by unfold entry; rw [hs,map_neg]; rfl)

theorem exact_row : ExactCut (fun i : Fin m => (T i).orderAt s) (portOrder (P.exitList l s a))
    h (P.probes l s a) g.row (g.factor^2) := by
  refine ⟨⟨fun j => (g.R _).property,?_⟩,g.pair.orderRows.symm.trans g.activeOrder,?_⟩
  · intro j k hk
    obtain ⟨z,rfl⟩ := g.pair.orderRows.surjective j
    exact g.row_lead z k hk
  · have he : cutMatrix (g.pair.orderRows.symm.trans g.activeOrder) g.row =
        (g.gridLift g.activeOrder).submatrix g.pair.orderRows.symm g.pair.orderRows.symm := by
      ext i j
      exact (g.grid_at _ _).symm
    rw [he,det_submatrix_equiv_self,grid_det]

end Move

theorem common_middle (g : ∀ h, P.Move l s h a) :
    ∃ y : Port (P.exitList l s a) → Fin m → E, ∀ h, 0 < h →
      ExactCut (fun i : Fin m => (T i).orderAt s) (portOrder (P.exitList l s a))
        h (P.probes l s a) (fun i => y i.val) ((g h).factor^2) :=
  exact_common (fun h => (g h).factor^2) (fun h _ => ⟨(g h).row,(g h).exact_row⟩)

end Stage
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset
open scoped Classical
noncomputable section
variable {E I J N : Type} [Field E] [Fintype I] [Fintype J] [LinearOrder J] [Fintype N]
    {q : I → ℕ} {d : J → ℕ} {h : ℕ} {C : Matrix I J E} {x : Live d h → I → E}
    (R : I → N → E) (w : J → (N → E) →ₗ[E] E) (hw : ∀ i j, w j (R i) = C i j)
    (hx : Cutting q d h C x)

def realised (R : I → N → E) (x : Live d h → I → E) (j : Live d h) :=
  ∑ i, x j i • R i

omit [Fintype J] [Fintype N] in
include hw hx in
theorem realised_read (i : Live d h) (j : J) (hle : j ≤ i.val) :
    Signed (w j (realised R x i)) (if j = i.val then 1 else 0) := by
  simp only [realised,map_sum,map_smul,smul_eq_mul,hw]
  exact hx.2 i j hle

omit [Fintype J] [Fintype N] in
include hw hx in
theorem realised_leaders :
    HasLeaders (fun j : Live d h => w j.val) (realised R x) := by
  constructor
  · intro j
    have he := realised_read R w hw hx j j.val le_rfl
    rw [ite_eq_left rfl] at he
    exact mt he.zero.mp one_ne_zero
  · intro j k hk
    have hv : k.val < j.val := hk
    have he := realised_read R w hw hx j k.val hv.le
    rw [ite_eq_right hv.ne] at he
    exact he.zero.mpr rfl

include hw hx in
theorem cut_span (e : Live d h ≃ Live q h) :
    Submodule.span E (Set.range (realised R x)) = layer R q h := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.sum_mem
    intro i _
    rcases lt_or_ge (q i) h with hi | hi
    · rw [hx.1 j i hi,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  rw [finrank_span_eq_card (realised_leaders R w hw hx).independent,Fintype.card_congr e]
  exact finrank_range_le_card _

include hw hx in
theorem cut_independent (e : Live d h ≃ Live q h) :
    LinearIndependent E (fun i : Live q h => R i.val) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Live q h) = finrank E (layer R q h)
  rw [← cut_span R w hw hx e,finrank_span_eq_card (realised_leaders R w hw hx).independent]
  exact (Fintype.card_congr e).symm

include hw hx in
theorem cut_pivots (e : Live d h ≃ Live q h) (A : J → Prop)
    (ha : ∀ i j, i ≤ j → A j → A i) :
    finrank E (↥(layer R q h ⊓ kernelHead w A)) =
      Fintype.card {j : Live d h // ¬ A j.val} := by
  let W := fun j : Live d h => w j.val
  let A' := fun j : Live d h => A j.val
  have hA : ∀ i j, i ≤ j → A' j → A' i := fun i j hij => ha _ _ hij
  have hl := realised_leaders R w hw hx
  have he : layer R q h ⊓ kernelHead w A =
      Submodule.span E (Set.range (realised R x)) ⊓ kernelHead W A' := by
    rw [← cut_span R w hw hx e]
    apply le_antisymm
    · exact fun _ hv => ⟨hv.1,fun j => hv.2 j.val⟩
    rw [hl.span A' hA]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Submodule.subset_span (Set.mem_range_self _),fun k hk => ?_⟩
    have ht : k < j.val.val := lt_of_not_ge fun hh => j.property (ha _ _ hh hk)
    have hs := realised_read R w hw hx j.val k ht.le
    rw [ite_eq_right ht.ne] at hs
    exact hs.zero.mpr rfl
  rw [he]
  exact hl.rank A' hA

end
end Erdos137.Scalar.Frame
