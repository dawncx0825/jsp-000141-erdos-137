import ScalarFrameTest
import ScalarFrameBlock
import ScalarFrameInstall
import ScalarTriangle
import ScalarFrameBill


namespace Erdos137.Scalar
noncomputable section

private def advance {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m+1) ≃ Fin (n+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

theorem perm_indices {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨advance e,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact he i
  | swap a b xs =>
    refine ⟨Equiv.swap 0 (Fin.succ (0 : Fin (xs.length+1))),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by intro w; have := congrArg Fin.val w; simp at this)]
        rfl
  | trans _ _ ih ik =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := ik
    exact ⟨e.trans f,fun i => (he i).trans (hf _)⟩

theorem zip_match {α β : Type} {xs ys : List α} {as bs : List β}
    (hx : xs.length = as.length) (hy : ys.length = bs.length)
    (h : (xs.zip as).Perm (ys.zip bs)) :
    ∃ e : Fin as.length ≃ Fin bs.length, ∀ i,
      xs.get (Fin.cast hx.symm i) = ys.get (Fin.cast hy.symm (e i)) ∧
      as.get i = bs.get (e i) := by
  obtain ⟨e,he⟩ := perm_indices h
  have ha : (xs.zip as).length = as.length := by simp [hx]
  have hb : (ys.zip bs).length = bs.length := by simp [hy]
  refine ⟨(finCongr ha.symm).trans (e.trans (finCongr hb)),fun i => ?_⟩
  have ht := he (Fin.cast ha.symm i)
  simp only [List.get_eq_getElem,List.getElem_zip,Prod.mk.injEq] at ht
  exact ht

variable {V : Type} [AddCommGroup V] {xs ys : List V}

theorem Leads.at_block (h : Leads xs ys) (n : ℕ) (hx : n < xs.length) (hy : n < ys.length)
    (hz : ∀ i (hi : i < n), ys[i]'(hi.trans hy) = 0) :
    Signed xs[n] ys[n] := by
  induction xs generalizing ys n with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [Leads] at h
      cases n with
      | zero => exact h.1
      | succ n =>
        have hh : y = 0 := hz 0 (Nat.succ_pos n)
        exact ih (h.2 (h.1.zero.mpr hh)) n (Nat.lt_of_succ_lt_succ hx)
          (Nat.lt_of_succ_lt_succ hy) (fun i hi => hz (i+1) (Nat.succ_lt_succ hi))

end
end Erdos137.Scalar

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Module NumberField Matrix Finset Filter Topology Real
open scoped Classical ComplexConjugate
noncomputable section
variable {n : ℕ}

theorem live_desc (q : Fin (n+1) → ℕ) (hq : Monotone q) (h : ℕ) :
    ∃ (k : ℕ) (hk : k ≤ n+1) (e : Fin k ≃ Live q h), ∀ i, (e i).val = desc hk i := by
  have hc : ∃ r ≤ n+1, ∀ j : Fin (n+1), h ≤ q j ↔ r ≤ j.val := by
    let s := Finset.univ.filter (fun j => h ≤ q j)
    by_cases hs : s.Nonempty
    · refine ⟨(s.min' hs).val,(s.min' hs).isLt.le,fun j => ?_⟩
      exact ⟨fun hj => s.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩),
        fun hj => ((mem_filter.mp (s.min'_mem hs)).2).trans (hq hj)⟩
    · refine ⟨n+1,le_rfl,fun j => ⟨fun hj => ?_,fun hj => (not_le.mpr j.isLt hj).elim⟩⟩
      exact (hs ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim
  obtain ⟨r,hr,hc⟩ := hc
  let hk : n+1-r ≤ n+1 := Nat.sub_le _ _
  let f : Fin (n+1-r) → Live q h := fun i => ⟨desc hk i,(hc _).mpr (by
    change r ≤ n-i.val
    omega)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => desc_inj hk (congrArg Subtype.val h),?_⟩
    intro j
    have hj := (hc j.val).mp j.property
    refine ⟨⟨n-j.val.val,by omega⟩,Subtype.ext (Fin.ext ?_)⟩
    change n-(n-j.val.val) = j.val.val
    omega
  exact ⟨_,hk,Equiv.ofBijective f hf,fun i => rfl⟩

variable {E : Type} [Field E] [NumberField E] {u : E} (hu : u^2=3)

theorem gram_eval {I : Type} (v : InfinitePlace E)
    (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hb : B.det ≠ 0)
    (R : Matrix I (Fin (n+1)) E) :
    rowGram (fun i => evaluate v (normEquiv B hb) (R i)) =
      ((R.map v.embedding * B)*(R.map v.embedding * B)ᴴ)ᵀ := by
  ext i j
  rw [transpose_apply,Matrix.mul_apply]
  change inner ℂ (WithLp.toLp 2 ((fun i' => v.embedding (R i i')) ᵥ* B) : EuclideanSpace ℂ (Fin (n+1)))
    (WithLp.toLp 2 ((fun j' => v.embedding (R j j')) ᵥ* B) : EuclideanSpace ℂ (Fin (n+1))) = _
  simp only [PiLp.inner_apply,RCLike.inner_apply,conjTranspose_apply,RCLike.star_def]
  rfl

theorem main_piece (a : Piece E n) (v : InfinitePlace E)
    (R : Matrix (Fin 2) (Fin 2) E) (he : a.R = rho n R)
    (hd : ‖(v.embedding.mapMatrix R).det‖ = 1)
    (hq : Monotone a.q) (L : ℝ)
    (hl : let W := v.embedding.mapMatrix R * split u v
          ‖W 0 0‖^2 + ‖W 0 1‖^2 = exp (2*L)) (h : ℕ) :
    a.amount (mainMeter n u) (mainMeter_det hu n) v h =
      ∑ i : Live a.q h, gs n L i.val.val := by
  obtain ⟨k,hk,e,he'⟩ := live_desc a.q hq h
  let B := mainMeter n u v
  let H := mainMeter_det hu n v
  let V := (rho n R).submatrix (desc hk) id
  have hV : ((evaluate v (normEquiv B H)) ∘ a.vectors h) ∘ e =
      (fun i => evaluate v (normEquiv B H) (V i)) := by
    funext i
    change evaluate v (normEquiv B H) (a.R (e i).val) = _
    rw [he,he']
    rfl
  have ht : V.map v.embedding * B =
      restrict hk (mainBlock n (v.embedding.mapMatrix R * split u v)) := by
    have hv : V.map v.embedding = restrict hk (rho n (v.embedding.mapMatrix R)) := by
      rw [← rho_map]
      rfl
    rw [hv,← main_right]
    ext i j
    simp only [restrict,Matrix.mul_apply,submatrix_apply,id_eq,B,mainMeter]
  have hdet : ‖(v.embedding.mapMatrix R * split u v).det‖ = 1 := by
    rw [det_mul,norm_mul,hd,split_one hu,one_mul]
  have hvol := norm_gram hk (v.embedding.mapMatrix R * split u v) hdet L hl
  dsimp only at hvol
  rw [Piece.amount,← logVol_perm _ e,hV,logVol,gram_eval v B H V,ht,det_transpose,
      hvol,Real.log_exp,← Equiv.sum_comp e (fun i => gs n L i.val.val)]
  simp_rw [he']
  rw [gsPrefix]
  ring

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open NumberField Finset Matrix Module Filter Topology Sink Setting Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {I G E : Type} [Field E] [NumberField E] [Fintype G] [Fintype I]
    {X N Z : ℕ} (F : Family G E I X) (u : E) (hu : u^2=3)

theorem live_sum {n : ℕ} (q : Fin (n+1) → ℕ) (h : ∀ i, q i ≤ Z)
    (g : Fin (n+1) → ℝ) :
    (∑ k ∈ range Z, ∑ i : Live q (k+1), g i.val) = ∑ i, (q i:ℝ) * g i := by
  have he (k : ℕ) :
      (∑ i : Live q (k+1), g i.val) = ∑ i, if k < q i then g i else 0 := by
    rw [← sum_filter]
    exact (Finset.sum_subtype (p:=fun i : Fin (n+1) => k+1 ≤ q i)
      (univ.filter (fun i => k < q i)) (fun i => by simp) g).symm
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show ((range Z).filter (fun k => k < q i)) = range (q i) by
    ext k
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun hk => hk.trans_le (h i))]
  rw [sum_const,card_range,nsmul_eq_mul]

def markPart (N : ℕ) (i : I) (s : F.J i × Cell X) : Piece E (2*N) :=
  let A := (F.slice i).setting (F.A i) (F.det i)
  { R := rho (2*N) (F.A i s.1)
    det := by rw [rho_det]; exact pow_ne_zero _ (F.det _ _)
    q := clipped N (A.t s) (A.a s) N N }

omit [Fintype G] [Fintype I] [NumberField E] in
theorem mark_level (r q : ℕ) (i : I) (s : F.J i × Cell X) (h : ℕ) :
    (markPart F (r*q) i s).level h = (F.unit r q i).output (s,h) := by
  unfold Family.unit
  rw [Envelope.complete_output]
  rfl

omit [Fintype G] [Fintype I] in
theorem mark_sum (hz : 32*N ≤ Z) (i : I) (s : F.J i × Cell X)
    (v : InfinitePlace E) (hd : ‖(v.embedding.mapMatrix (F.A i s.1)).det‖ = 1)
    (L : ℝ) (hl : let W := v.embedding.mapMatrix (F.A i s.1) * split u v; ‖W 0 0‖^2 + ‖W 0 1‖^2 = Real.exp (2*L)) :
    let z := (F.slice i).slot s
    ∑ h ∈ range Z, (markPart F N i s).amount (mainMeter (2*N) u)
      (mainMeter_det hu _) v (h+1) =
      ∑ j ∈ range (2*N+1), order (2*N) (bandTrace z) (bandOrder z) j * gs (2*N) L j := by
  intro z
  let A := (F.slice i).setting (F.A i) (F.det i)
  have hc := A.cap s
  have ht := (F.slice i).cast_orders (F.A i) (F.det i) s
  have hm : Monotone (markPart F N i s).q := clipped_monotone .. 
  have hb (j) : (markPart F N i s).q j ≤ Z := by
    have hb : A.t s ≤ 8 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<9))
    refine (clipped_upper N (A.t s) (A.a s) N N j).trans (le_trans ?_ hz)
    have h1 := Nat.mul_le_mul_left (2*N) hb
    have h2 := Nat.mul_le_mul_right N hc
    nlinarith
  have he (j : Fin (2*N+1)) : ((markPart F N i s).q j:ℝ) =
      order (2*N) (bandTrace z) (bandOrder z) j.val := by
    dsimp only [z]
    rw [← ht.1,← ht.2]
    exact clipped_final _ _ _ hc j
  simp_rw [main_piece hu (markPart F N i s) v (F.A i s.1) rfl hd hm L hl]
  rw [live_sum (markPart F N i s).q hb (fun i => gs (2*N) L i.val)]
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun j =>
    order (2*N) (bandTrace z) (bandOrder z) j * gs (2*N) L j) _

def weighted (n : ℕ) (s : BandSlot G X) (L : ℝ) :=
  ∑ i ∈ range (n+1), order n (bandTrace s) (bandOrder s) i * gs n L i

omit [Fintype G] in
theorem weighted_mean (n : ℕ) (s : BandSlot G X) (L : InfinitePlace E → ℝ) (H : ℝ)
    (hm : s.2.1 = true → (∑ v : InfinitePlace E, (v.mult:ℝ)*L v) = degree E * H) :
    (∑ v : InfinitePlace E, (v.mult:ℝ)*weighted n s (L v)) / degree E = weighted n s H := by
  have hs : ∑ v : InfinitePlace E, (v.mult:ℝ) = degree E := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq]; rfl
  have hw : bandOrder s*(∑ v : InfinitePlace E, (v.mult:ℝ)*L v) = bandOrder s*(degree E*H) := by
    by_cases h : s.2.1 = true
    · rw [hm h]
    · simp [bandOrder,h]
  have hs' (x : ℝ) : (∑ v : InfinitePlace E, (v.mult:ℝ)*x) = degree E * x := by
    rw [← sum_mul,hs]
  simp_rw [weighted,gs_weighted]
  simp_rw [mul_add _ (index _ * _ * _) _]
  rw [sum_add_distrib,hs',div_eq_iff deg_pos.ne']
  have hh := congrArg (fun x => index n*x) hw
  change index n * (bandOrder s * ∑ v : InfinitePlace E, (v.mult:ℝ) * L v) = _ at hh
  rw [show (∑ v : InfinitePlace E, (v.mult:ℝ)*(index n*bandOrder s * L v)) =
      index n * (bandOrder s * ∑ v : InfinitePlace E, (v.mult:ℝ)*L v) by
        simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,hh]
  ring

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Filter Topology Sink Setting
open scoped Classical
noncomputable section
variable {E U : Type} [Field E] {n : ℕ}

def strata (a : List (Piece E n)) (h : ℕ) := a.map (·.level h)

structure Match (a b : List (Piece E n)) (h : ℕ) (us cs : List U) where
  hu : us.length = a.length
  hc : cs.length = b.length
  e : Fin b.length ≃ Fin a.length
  align : ∀ i, cs.get (Fin.cast hc.symm i) = us.get (Fin.cast hu.symm (e i))
  M : ∀ i, (a.get (e i)).Rebase (b.get i) h

variable {a b : List (Piece E n)} {h : ℕ} {us cs : List U}

theorem match_pieces (hu : us.length = (strata a h).length)
    (hc : cs.length = (strata b h).length)
    (hp : (cs.zip (strata b h)).Perm (us.zip (strata a h))) :
    Nonempty (Match a b h us cs) := by
  obtain ⟨e,he⟩ := zip_match hc hu hp
  have ha : (strata a h).length = a.length := List.length_map _
  have hb : (strata b h).length = b.length := List.length_map _
  let f := (finCongr hb.symm).trans (e.trans (finCongr ha))
  refine ⟨⟨hu.trans ha,hc.trans hb,f,fun i => (he (Fin.cast hb.symm i)).1,fun i => ?_⟩⟩
  apply Classical.choice
  apply Piece.rebase
  have h' := (he (Fin.cast hb.symm i)).2.symm
  simp only [strata,List.get_eq_getElem,List.getElem_map] at h'
  exact h'

variable [NumberField E] {B : Meter E n} {hb : ∀ v, (B v).det ≠ 0}

def bill (a : List (Piece E n)) (B : Meter E n) (hb : ∀ v, (B v).det ≠ 0)
    (v : InfinitePlace E) (h : ℕ) := (a.map (·.amount B hb v h)).sum

theorem pieces_bill_eq (a : List (Piece E n)) (v : InfinitePlace E) (h : ℕ) :
    bill a B hb v h = ∑ j : Fin a.length, (a.get j).amount B hb v h := by
  rw [← List.sum_ofFn]
  change _ = (List.ofFn ((fun x : Piece E n => x.amount B hb v h) ∘ a.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]
  rfl

def Match.price (t : Match a b h us cs) (v : InfinitePlace E) :=
  ∑ i, Real.log ‖v.embedding (t.M i).M.det‖

theorem Match.price_eq (t : Match a b h us cs) (v : InfinitePlace E) :
    t.price v = bill b B hb v h - bill a B hb v h := by
  rw [Match.price,pieces_bill_eq,pieces_bill_eq,← Equiv.sum_comp t.e (fun i => (a.get i).amount B hb v h),
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (t.M i).fee B hb v

variable {N : ℕ} {S C X : Type} {T : ℕ → Request S C X}
    {B' : Meter E (2*N)} {hb' : ∀ v, (B' v).det ≠ 0}
    {ts : List (Row E S N)} (R : Rack ts T B' hb')

def pieces (l : ℕ) (s : S) := List.ofFn (rackPiece R l s)

theorem pieces_strata (l : ℕ) (s : S) (h : ℕ) :
    strata (pieces R l s) h = ts.map (· (s,h)) := by
  rw [strata,pieces,List.map_ofFn]
  simp only [Function.comp_def,rackPiece_level]
  change List.ofFn ((fun x : Row E S N => x (s,h)) ∘ ts.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem pieces_bill (l : ℕ) (s : S) (h : ℕ) (v : InfinitePlace E) :
    bill (pieces R l s) B' hb' v h = levelAmount R v s h l := by
  rw [bill,pieces,List.map_ofFn,List.sum_ofFn]
  rfl

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame.Stage
open Module NumberField Matrix Finset Filter Topology Sink Setting
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] [NumberField E] {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)} (P : Stage A T D B hb m d)

def exitList (l : ℕ) (s : S) (a : Piece E (2*N)) :=
  let rest := pieces P.rest l s
  rest.take P.xs.length ++ a :: rest.drop P.xs.length

theorem exit_strata (l : ℕ) (s : S) (a : Piece E (2*N)) (h : ℕ)
    (he : a.level h = A.output (s,h)) :
    strata (P.exitList l s a) h =
      P.xs.map (· (s,h)) ++ A.output (s,h) :: P.ys.map (· (s,h)) := by
  have hr := pieces_strata P.rest l s h
  unfold strata at hr
  simp only [exitList,strata,List.map_append,List.map_cons,List.map_take,List.map_drop,
    hr,he,List.take_left' (List.length_map _),List.drop_left' (List.length_map _)]

theorem exit_bill (l : ℕ) (s : S) (a : Piece E (2*N)) (h : ℕ) (v : InfinitePlace E) :
    bill (P.exitList l s a) B hb v h = a.amount B hb v h + levelAmount P.rest v s h l := by
  rw [← pieces_bill]
  unfold bill exitList
  simp only [List.map_append,List.map_cons,List.map_take,List.map_drop,List.sum_append,List.sum_cons]
  rw [add_left_comm,← List.sum_append,List.take_append_drop]

structure Move (l : ℕ) (s : S) (h : ℕ) (a : Piece E (2*N)) where
  cs : List (A.U →ₗ[E] Space E N)
  R : Module.End E (active E (fun i : Fin m => (T i).orderAt s) h)
  det : LinearMap.det R ^ 2 = 1
  lead : ∀ x : active E (fun i : Fin m => (T i).orderAt s) h,
    Leads (Chain.vals (P.fs ++ A.read :: P.gs) (P.initial l (R x).val))
      (Chain.vals cs (P.initial l x.val))
  pair : Match (pieces P.first l s) (P.exitList l s a) h P.us cs

theorem move (l : ℕ) (s : S) (h : ℕ) (a : Piece E (2*N)) (he : a.level h = A.output (s,h)) :
    Nonempty (P.Move l s h a) := by
  obtain ⟨cs,R,hc,hp,hd,hl⟩ := P.triangular_lift l s h
  refine ⟨⟨cs,R,hd,hl,Classical.choice ?_⟩⟩
  apply match_pieces
  · rw [pieces_strata]
    exact (P.built.triangular (s,h)).1
  · rw [P.exit_strata l s a h he]
    exact hc
  · rw [pieces_strata,P.exit_strata l s a h he]
    exact hp

variable {P} {l h : ℕ} {s : S} {a : Piece E (2*N)}

def Move.price (g : P.Move l s h a) (v : InfinitePlace E) :=
  Real.log ‖v.embedding (LinearMap.det g.R)‖ + g.pair.price v

theorem Move.price_eq (g : P.Move l s h a) (v : InfinitePlace E) :
    g.price v = a.amount B hb v h + P.adjustment v s h l := by
  have hf : Real.log ‖v.embedding (LinearMap.det g.R)‖ = 0 := by
    have hs : ‖v.embedding (LinearMap.det g.R)‖ ^ 2 = 1 := by
      rw [← norm_pow,← map_pow,g.det,map_one,norm_one]
    rw [show ‖v.embedding (LinearMap.det g.R)‖ = 1 by
      nlinarith [norm_nonneg (v.embedding (LinearMap.det g.R))],Real.log_one]
  rw [Move.price,hf,zero_add,Match.price_eq (B:=B) (hb:=hb),
    P.exit_bill,pieces_bill,adjustment,add_sub_assoc]

end
end Erdos137.Scalar.Frame.Stage


namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Real
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem log_bundle (v : InfinitePlace E) (t : Finset I) (f : I → E) (hf : ∀ i, f i ≠ 0) :
    log ‖v.embedding (∏ i ∈ t, f i)‖ = ∑ i ∈ t, log ‖v.embedding (f i)‖ := by
  rw [map_prod,norm_prod,log_prod]
  exact fun i _ => norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (hf i))

namespace Stage.Move
variable {S C X : Type} {N m d : ℕ} {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)} {P : Stage A T D B hb m d}
    {l h : ℕ} {s : S} {a : Piece E (2*N)} (g : P.Move l s h a)

def factor := (LinearMap.det g.R) * ∏ i, (g.pair.M i).M.det

theorem factor_ne : g.factor ≠ 0 := by
  have he := g.det
  exact mul_ne_zero ((pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (he.trans_ne one_ne_zero))
    (prod_ne_zero_iff.mpr fun i _ => (g.pair.M i).det)

theorem log_factor (v : InfinitePlace E) : log ‖v.embedding g.factor‖ = g.price v := by
  have ht := mul_ne_zero_iff.mp g.factor_ne
  rw [factor,map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ht.1))
    (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ht.2)),
    log_bundle v univ (fun i => (g.pair.M i).M.det) (fun i => (g.pair.M i).det),
    price]
  rfl

end Stage.Move
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real Filter Topology
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

def steps (l : ℕ) (i : I) (s : F.J i × Cell X) (b : ℕ) :
    (P i).middle.Move l s b (markPart F (r*q) i s) :=
  Classical.choice ((P i).middle.move l s b _ (mark_level F r q i s b))

def archWeight (F : Family G E I X) (i : I) (v : InfinitePlace E) (s : F.J i × Cell X) :=
  bandMass ((F.slice i).slot s)*(v.mult:ℝ)/degree E

def total (l : ℕ) :=
  ∑ i, ∑ v, ∑ s, archWeight F i v s * ∑ b ∈ range Z, (steps (hu:=hu) P l i s (b+1)).price v

def multiplier (l : ℕ) (i : I) (s : F.J i × Cell X) :=
  ∏ b ∈ range Z, (steps (hu:=hu) P l i s (b+1)).factor

omit [Fintype I] in
theorem multiplier_ne (l : ℕ) (i : I) (s : F.J i × Cell X) :
    multiplier (hu:=hu) P l i s ≠ 0 :=
  prod_ne_zero_iff.mpr (fun b _ => (steps (hu:=hu) P l i s (b+1)).factor_ne)

def archLog (x : E) :=
  (∑ v : InfinitePlace E, (v.mult:ℝ)*log ‖v.embedding x‖)/degree E

theorem total_det (l : ℕ) :
    total (hu:=hu) P l = ∑ i, ∑ s, bandMass ((F.slice i).slot s)*archLog (multiplier (hu:=hu) P l i s) := by
  unfold total
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [archLog,sum_div,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [multiplier,log_bundle v (range Z) _ (fun b => (steps (hu:=hu) P l i s (b+1)).factor_ne)]
  simp only [Stage.Move.log_factor,archWeight]
  ring

theorem graphDet_total (l a : ℕ) (j : FinitePlace E → Fin 12)
    (p : Inputs F r (2*(r*q)) k → Profile) (z : Inputs F r (2*(r*q)) k → ℕ)
    (V : InfinitePlace E → Matrix (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k))
      (Coordinates (2*(r*q)) (Inputs F r (2*(r*q)) k)) ℂ) :
    graphDet (total (hu:=hu) P l) p ((graph hu a j (2*(r*q)) _).scale V z 1) =
      (∑ i, ∑ s, bandMass ((F.slice i).slot s)*archLog (multiplier (hu:=hu) P l i s)) -
        ∑ i, (p i).R*log (z i:ℝ) := by
  rw [total_det (hu:=hu)]
  rfl

structure ArchData (F : Family G E I X) (u : E) (H U : G → ℝ) where
  L : InfinitePlace E → G × Bool → ℝ
  det : ∀ v : InfinitePlace E, ∀ i j, ‖(v.embedding.mapMatrix (F.A i j)).det‖ = 1
  length : ∀ v : InfinitePlace E, ∀ i j,
      let W := v.embedding.mapMatrix (F.A i j) * split u v
      ‖W 0 0‖^2 + ‖W 0 1‖^2 = exp (2 * L v ((F.slice i).label j))
  mean : ∀ g, ∑ v : InfinitePlace E, (v.mult:ℝ) * L v (g,true) = degree E * (H g + U g)

variable {H U : G → ℝ} (B : ArchData F u H U)

omit [Fintype I] in
theorem archMean (i : I) (s : F.J i × Cell X) (n : ℕ) :
    let z := (F.slice i).slot s
    ∑ v : InfinitePlace E, archWeight F i v s * weighted n z (B.L v ((F.slice i).label s.1)) =
      bandMass z * weighted n z (H z.1 + U z.1) := by
  intro z
  have hb : z.2.1 = true → ∑ v : InfinitePlace E, (v.mult:ℝ)*B.L v ((F.slice i).label s.1) =
      degree E * (H z.1 + U z.1) := by
    intro h
    rw [show (F.slice i).label s.1 = (z.1,true) from Prod.ext rfl h,B.mean]
  have hw := weighted_mean n z (fun v => B.L v ((F.slice i).label s.1)) _ hb
  conv_rhs => rw [← hw,sum_div,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold archWeight
  dsimp only [z]
  ring

variable [Fintype G]

set_option maxHeartbeats 900000 in
include B in
theorem total_eq (hZ : 32*(r*q) ≤ Z) (l : ℕ) :
    total (hu:=hu) P l = leadingRows X (2*(r*q)) H U +
      ∑ i, (P i).middle.fees Z (archWeight F i) l := by
  rw [total,leadingRows,← Equiv.sum_comp F.slots,Fintype.sum_sigma,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Stage.fees
  simp only [Stage.Move.price_eq,sum_add_distrib,mul_add]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs (v : InfinitePlace E) := mark_sum F u hu hZ i s v (B.det v i s.1)
    (B.L v ((F.slice i).label s.1)) (B.length v i s.1)
  simp_rw [hs]
  exact archMean B i s (2*(r*q))

include B in
theorem total_limit (hZ : 32*(r*q) ≤ Z) :
    Tendsto (total (hu:=hu) P) atTop (𝓝 (leadingRows X (2*(r*q)) H U)) := by
  have hlim := tendsto_finsetSum (f:=fun i => (P i).middle.fees Z (archWeight F i))
    (a:=fun _ => (0:ℝ)) univ (fun i _ => (P i).middle.fees_limit Z (archWeight F i))
  have he := hlim.const_add (leadingRows X (2*(r*q)) H U)
  simp only [sum_const_zero,add_zero] at he
  exact he.congr' (Eventually.of_forall (fun l => (total_eq (hu:=hu) P B hZ l).symm))

variable [IsTotallyComplex E]

set_option maxHeartbeats 1200000 in
include B in
theorem compare_layout (a : ℕ) (j : FinitePlace E → Fin 12) (hZ : 32*(r*q) ≤ Z)
    (p f : Inputs F r (2*(r*q)) k → Profile) (leaf : Inputs F r (2*(r*q)) k → ℝ)
    (V : ℝ)
    (hr : let n := 2*(r*q)
          (∑ i, (p i).R) = degree E*(n+1)*n*(Trace.profile X).R + ∑ i, (f i).R)
    (ht : ∀ᶠ l in atTop, graphTest hu a j X (2*(r*q)) p f leaf V (total (hu:=hu) P l) (rows P l)) :
    let n := 2*(r*q)
    let e := degree E
    let T := Trace.profile X
    V + (∑ i, (f i).C) ≤ n*T.R*(e*(n+1)*n*T.B - e*gram n) +
      (∑ i, (f i).B*(f i).R/e) + e*(index n * chargeSum E a) +
      (∑ i, (p i).bill e (leaf i)) +
        (leadingRows X n H U + log (budget F r k n) * ∑ i, (p i).R) :=
  compare_rows hu a j P p f leaf V _ _ (total_limit (hu:=hu) P B hZ) hr ht

end
end Erdos137.Scalar.Frame
