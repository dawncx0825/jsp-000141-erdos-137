import GeomRouting

/- Ordinary columns in an arbitrary mixed routing. Both signal and
   noise terms are sent by their actual path products in the same
   shifted arena. Negative auxiliary weights are allowed. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators

theorem High.multiplier {A α I : Type} [Field A] [Finite α] (w : α → ℝ)
    (x : I → α) (s : Finset I) :
    High w (∑ j ∈ s, w (x j)) (∏ j ∈ s, (MvPolynomial.X (x j) : MvPolynomial α A)) := by
  let := Fintype.ofFinite α
  induction s using Finset.induction_on with
  | empty => simpa using (High.const (w := w) (1 : A))
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi]; exact (High.var _).mul ih

namespace Multiplex.Routing
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

def coord (b : ℕ) (i : D) (j : R.ι i) : R.Vars b := some (.inl ⟨i,j⟩)

def ordinary (T : ℝ) (b : ℕ) (i : D) (x : P.Assign b) :
    MvPolynomial (R.Vars b) (AlgebraicClosure E) :=
  ∑ t, (∏ j ∈ R.path i (R.slot i t), MvPolynomial.X (R.coord b i j)) *
    MvPolynomial.C ((P.rig (algebraMap E (AlgebraicClosure E)) 1 T true b).coeff i t x)

omit [Finite X] [Nonempty X] in
theorem ordinary_integral (T : ℝ) (b : ℕ) (i : D) (x : P.Assign b) :
    ordinary R T b i x ∈ intPoly _ _ := by
  refine sum_mem fun t _ => mul_mem (prod_mem fun _ _ => intPoly_X _) ?_
  exact intPoly_C ((P.rig (algebraMap E (AlgebraicClosure E)) 1 T true b).integral i t x)

omit [Finite X] [Nonempty X] in
theorem ordinary_seed (T : ℝ) (b : ℕ) (i : D) (x : P.Assign b) :
    specialize (ordinary R T b i x) =
      (R.experiment (algebraMap E (AlgebraicClosure E)) T b).poly i x := by
  simp [ordinary,specialize,coord,Newton.coord]
  unfold Wired.poly PowerPrice.Rig.signal
  simp only [experiment,map_sum,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  simp [apply_ite (⇑(MvPolynomial.C : AlgebraicClosure E →+* MvPolynomial (R.ports b) (AlgebraicClosure E))),
    Wired.route,PowerPrice.sig]

omit [Finite X] [Nonempty X] in
theorem ordinary_high {T : ℝ} {b : ℕ} (w : R.Vars b → ℝ)
    (i : D) (x : P.Assign b) (h : ∀ t, 0 ≤ ∑ j ∈ R.path i (R.slot i t), R.edge w i j) :
    High w 0 (ordinary R T b i x) := by
  let := Fintype.ofFinite (R.Vars b)
  refine High.sum fun t _ => ?_
  exact ((High.multiplier w (R.coord b i) (R.path i (R.slot i t))).right _).weaken (h t)

def suffix (T : ℝ) (b : ℕ) (i : D) (a : R.ι i) (x : P.Assign b) :
    MvPolynomial (R.Vars b) (AlgebraicClosure E) :=
  ∑ t, (∏ j ∈ (R.path i (R.slot i t)).erase a, MvPolynomial.X (R.coord b i j)) *
    MvPolynomial.C ((P.rig (algebraMap E (AlgebraicClosure E)) 1 T true b).coeff i t x)

omit [Finite X] [Nonempty X] in
theorem suffix_int (T : ℝ) (b : ℕ) (i : D) (a : R.ι i) (x : P.Assign b) :
    R.suffix T b i a x ∈ intPoly _ _ := by
  refine sum_mem fun t _ => mul_mem (prod_mem fun _ _ => intPoly_X _) ?_
  exact intPoly_C ((P.rig (algebraMap E (AlgebraicClosure E)) 1 T true b).integral i t x)

omit [Finite X] [Nonempty X] in
theorem factor_head (T : ℝ) (b : ℕ) (i : D) (a : R.ι i) (x : P.Assign b)
    (ha : ∀ t, a ∈ R.path i (R.slot i t)) :
    MvPolynomial.X (R.coord b i a) * R.suffix T b i a x = R.ordinary T b i x := by
  rw [suffix,Finset.mul_sum,ordinary]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc,mul_prod_erase _ (fun j => (MvPolynomial.X (R.coord b i j) : MvPolynomial (R.Vars b) (AlgebraicClosure E))) (ha t)]

omit [Finite X] [Nonempty X] in
theorem suffix_seed (T : ℝ) (b : ℕ) (i : D) (a : R.ι i) (x : P.Assign b)
    (ha : ∀ t, a ∈ R.path i (R.slot i t)) :
    MvPolynomial.X (Sum.inl ⟨i,a⟩ : R.ports b) * specialize (R.suffix T b i a x) =
      (R.experiment (algebraMap E (AlgebraicClosure E)) T b).poly i x := by
  rw [← ordinary_seed,← factor_head _ _ _ _ a _ ha,map_mul]
  simp [specialize,coord,Newton.coord]

omit [Finite X] [Nonempty X] [Fintype J] [Fintype D] [NumberField E] in
theorem split_head (i : D) (t : P.Term i) :
    ((0,none) : P.Term i) ∈ mixPath P i t := by
  have h : ((0,none) : P.Term i) ∈ Multiplex.path P i t :=
    mem_image.mpr ⟨0,mem_Iic.mpr (Fin.zero_le _),rfl⟩
  unfold mixPath
  split
  · exact h
  · exact mem_insert_of_mem h

omit [Finite X] [Nonempty X] [Fintype J] [Fintype D] [NumberField E] in
theorem split_radius (i : D) (w : P.Term i → ℝ) (ρ : Fin (N+1) → ℝ)
    (hslot : ∀ j, w (j,none) = ρ j)
    (hextra : (P.win i).tau ≠ 0 → w (reserve P i) = (P.win i).tau) (t : P.Term i) :
    ∑ j ∈ mixPath P i t, w j =
      (∑ k ∈ Iic t.1, ρ k) + if t.2.isSome then 0 else (P.win i).tau := by
  have he : ∑ j ∈ Multiplex.path P i t, w j = ∑ k ∈ Iic t.1, ρ k := by
    unfold Multiplex.path
    rw [sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
    simp_rw [hslot]
  unfold mixPath
  split
  · next h => rw [he]; rcases h with h | h <;> simp [h]
  · next h =>
    rw [sum_insert (reserve_free P i t),he,hextra (not_or.mp h).2,ite_eq_right (not_or.mp h).1]
    exact add_comm ..

variable {κ T : ℝ} {ρ : Radii P} {Q : ∀ b, R.Input b}

theorem ordinary_reading (h : ∀ b, Suitable R κ T ρ (Q b))
    (ho : (schedule U P κ ρ).OK T) (i : D)
    (he : ∀ᶠ b in atTop, (Q b).P i = R.ordinary T b i) :
    Bracket.Packet (run U R h ho) (output U R h ho) (fun _ : Unit => i) 0 := by
  have := Cone.costs
  have := bose
  have := profiles
  refine Bracket.ordinary _ _ ?_
  have hl : ∀ᶠ k in U.Z.U, (Q (U.Z.b k)).P i = R.ordinary T (U.Z.b k) i :=
    U.Z.tendsto_b.eventually he
  filter_upwards [(U.Z.coldLab U.P.v₀).eventually_fst.mpr hl] with k hk
  funext x
  change U.S.arena.eval (Q (U.Z.b k.1)).w ((Q (U.Z.b k.1)).P i x) = _
  rw [hk]
  simp only [ordinary,map_sum,map_mul,map_prod,Arena.eval_X,Arena.eval_C]
  rfl

end Multiplex.Routing
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Routing.ordinary_seed
#print axioms Erdos137.Relative.Multiplex.Routing.ordinary_reading

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {W : World L.series} {z : W.Val R.Data} [Profiles]

/-- A reading at absolute depth G is supplied on the signal at this slot
    once its part above the page floor is supplied by the window. -/
theorem signal_available (hz : W.Sees (cap R) z) (i : D) (j : Fin N)
    {G : ℝ → ℝ} (hg : Radial 0 G)
    (hd : ∀ r, 0 < r → listen ((S.port T i).level j) 0 G r ≤ S.depth T false i j r) :
    W.Has (L.view (P.win i).cut .id 0 G)
      (R.sIn W (fun k w => (z k w).1) i j) := by
  obtain ⟨hx,_⟩ := World.sees_prod.mp hz
  obtain ⟨hb,hs⟩ := (R.sees_pages false).mp hx
  have h := (R.channel_iff hb false i j).mp (hs i j)
  rw [Mux.Schedule.Run.at_slot] at h
  have ha := (R.ok.port i).level j
  have ht := (has_mul_iff (c := (P.win i).cut) hg ha L.val_one (R.typed_sIn hb i j) (R.at_sIn hb i j)).mpr
    (h.mono (L.view_mono (radial_listen ha le_rfl hg) (R.ok.window false i j).toRadial hd))
  simpa only [one_mul] using ht

theorem noise_available (hz : W.Sees (cap R) z) (u : P.Noise) (c : Cut)
    (hc : u.2.2.val ≤ c.I) {G : ℝ → ℝ} (hg : Radial 0 G)
    (hd : ∀ r, 0 < r → G r ≤ P.level S.h T u) :
    W.Has (L.view c .id 0 G) (R.nIn W (fun k w => (z k w).2) u) := by
  obtain ⟨_,hx⟩ := World.sees_prod.mp hz
  have hp : ∀ r, 0 < r → listen (P.level S.h T u) 0 G r = 0 := by
    intro r hr
    apply listen_eq_zero.mpr
    simpa using hd r hr
  have ht := has_mul_auto (c := c) hg (R.level_nonneg u) L.val_one
    ((R.typed_nIn hx u).mono hc) (R.at_nIn hx u) hp
  simpa only [one_mul] using ht

theorem source_available (hz : W.Sees (cap R) z) (i : D) (j : Fin N) (a : P.Piece i)
    {G : ℝ → ℝ} (hg : Radial 0 G)
    (hs : ∀ r, 0 < r → listen ((S.port T i).level j) 0 G r ≤ S.depth T false i j r)
    (hn : ∀ r, 0 < r → G r ≤ P.level S.h T ⟨i,j.castSucc,a⟩) :
    W.Has (L.view (P.win i).cut .id 0 G)
      (R.sIn W (fun k w => (z k w).1) i j +
       R.nIn W (fun k w => (z k w).2) ⟨i,j.castSucc,a⟩) :=
  (signal_available R hz i j hg hs).add (noise_available R hz _ _
    ((P.win i).cut.partition_parts.le a.property) hg hn)

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.source_available

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {W : World L.series} {z : W.Val R.Data} [Profiles]

/-- A column may be empty at a given absolute time. The last
    occupied slot is pure noise and need not coincide across columns. -/
inductive Source (P : Mux K A J D N)
  | empty
  | terminal (u : P.Noise)
  | slot (i : D) (j : Fin N) (a : P.Piece i)

def raw : Source P → signal L R.Data
  | .empty => 0
  | .terminal u => fun k x => R.noise k (x.2 u)
  | .slot i j a => fun k x => R.sig i k (x.1 (P.page i j)) +
      R.noise k (x.2 ⟨i,j.castSucc,a⟩)

def supplied (_R : S.Run T L) (c : Cut) (G : ℝ → ℝ) : Source P → Prop
  | .empty => True
  | .terminal u => u.2.2.val ≤ c.I ∧ ∀ r, 0 < r → G r ≤ P.level S.h T u
  | .slot i j a => (P.win i).cut = c ∧
      (∀ r, 0 < r → listen ((S.port T i).level j) 0 G r ≤ S.depth T false i j r) ∧
      (∀ r, 0 < r → G r ≤ P.level S.h T ⟨i,j.castSucc,a⟩)

omit [Profiles] [Finite X] [Nonempty X] in
theorem raw_typed {c : Cut} {G : ℝ → ℝ} {s : Source P} (hs : supplied R c G s) :
    ∀ᶠ k in L.U, (R.env k).Typed c.I (raw R s k) := by
  cases s with
  | empty => exact .of_forall fun _ _ _ _ => rfl
  | terminal u =>
    exact .of_forall fun k _ _ h => congrArg (R.noise k) (h.2 u hs.1)
  | slot i j a =>
    rw [← hs.1]
    filter_upwards [R.sig_typed i] with k hk
    intro x y he
    simp only [raw]
    rw [hk (he.1 (P.page i j)),he.2 ⟨i,j.castSucc,a⟩ ((P.win i).cut.partition_parts.le a.property)]

theorem raw_has (hz : W.Sees (cap R) z) {c : Cut} {G : ℝ → ℝ} {s : Source P}
    (hg : Radial 0 G) (hs : supplied R c G s) :
    W.Has (L.view c .id 0 G) (fun k w => raw R s k (z k w)) := by
  cases s with
  | empty => exact W.has_const _ (fun _ => 0)
  | terminal u => exact noise_available R hz u c hs.1 hg hs.2
  | slot i j a =>
    rw [← hs.1]
    exact source_available R hz i j a hg hs.2.1 hs.2.2

theorem raw_supply {I : Type} [Fintype I] (c : Cut) (G : I → ℝ → ℝ)
    (s : I → Source P) (hg : ∀ i, Radial 0 (G i)) (hs : ∀ i, supplied R c (G i) (s i)) :
    layer R.env c 0 G (fun i => raw R (s i)) ≤ cap R := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact (sees_layer (fun i => raw_typed R (hs i))).mpr
    ⟨hz.assigns,fun i => raw_has R hz (hg i) (hs i)⟩

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.raw_supply

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {W : World L.series} {z : W.Val R.Data} [Profiles]

/-- An error may depend on the conjugate signal and the inverse
    noise roots. The floors give the entire input pair to this map. -/
theorem error_available (hz : W.Sees (cap R) z) {G : ℝ → ℝ} (hg : Radial 0 G)
    (s : J) (u : P.Noise) (f : ∀ k : L.ι, X → Seed (R.b k.1) → L.R k)
    {c : Cut} {a d : ℝ} {m : ∀ k, L.R k} (hv : L.Val m d) (ha : 0 ≤ a)
    (hs : a ≤ S.raiseBy T s) (hn : a ≤ P.level S.h T u)
    (ht : W.Typed c.I (fun k w => f k ((z k w).1 s) ((z k w).2 u)))
    (hd : ∀ r, 0 < r → G r ≤ a + d / r) :
    W.Has (L.view c .id 0 G) (fun k w => m k * f k ((z k w).1 s) ((z k w).2 u)) := by
  obtain ⟨hx,hy⟩ := World.sees_prod.mp hz
  have hp := (R.sees_pageBase.mp ((R.sees_pages false).mp hx).1 s).assigns.zero
  have hq := (R.sees_noiseBase.mp hy u).zero
  rw [World.shift_at,sub_neg_eq_add,zero_add] at hp hq
  have he : W.At (up a) (fun k w => f k ((z k w).1 s) ((z k w).2 u)) :=
    (hp.cool (b := up a) (by simp [hs])).map₂ (hq.cool (by simp [hn])) f
  exact has_mul_auto hg ha hv ht he (fun r hr => listen_eq_zero.mpr (hd r hr))

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.error_available

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

theorem compact_budget {G : ℝ → ℝ} {a d M r₁ : ℝ} (hm : 0 ≤ M)
    (hd : 0 ≤ d) (hb : M * r₁ ≤ d) (h : ∀ r, 0 < r → G r ≤ a + M)
    (ht : ∀ r, r₁ < r → G r ≤ a) : ∀ r, 0 < r → G r ≤ a + d / r := by
  intro r hr
  rcases le_or_gt r r₁ with hr'|hr'
  · exact (h r hr).trans (add_le_add (le_refl a)
      ((le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hr' hm).trans hb)))
  · exact (ht r hr').trans (le_add_of_nonneg_right (div_nonneg hd hr.le))

omit [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
include R in
theorem slot_depth {G : ℝ → ℝ} (i : D) (j : Fin N)
    (h : ∀ r, 0 < r → G r ≤ (S.port T i).level j + S.depth T false i j r) :
    ∀ r, 0 < r → listen ((S.port T i).level j) 0 G r ≤ S.depth T false i j r := by
  intro r hr
  rw [listen,zero_div,add_zero]
  exact max_le ((R.ok.window false i j).le hr) (sub_le_iff_le_add'.mpr (h r hr))

structure Correction (c : Cut) (G : ℝ → ℝ) where
  s : J
  u : P.Noise
  f : ∀ k : L.ι, X → Seed (R.b k.1) → L.R k
  a : ℝ
  d : ℝ
  m : ∀ k : L.ι, L.R k
  val : L.Val m d
  nonneg : 0 ≤ a
  page : a ≤ S.raiseBy T s
  tap : a ≤ P.level S.h T u
  localMap : ∀ᶠ k : L.ι in L.U, (R.env k).Typed c.I (fun x => f k (x.1 s) (x.2 u))
  free : ∀ r, 0 < r → G r ≤ a + d / r

variable {R} {c : Cut} {G : ℝ → ℝ}

def Correction.term (e : Correction R c G) : signal L R.Data :=
  fun k x => e.m k * e.f k (x.1 e.s) (x.2 e.u)

omit [Finite X] [Nonempty X] in
theorem Correction.typed (e : Correction R c G) :
    ∀ᶠ k : L.ι in L.U, (R.env k).Typed c.I (e.term k) := by
  filter_upwards [e.localMap] with k hk
  exact fun _ _ h => congrArg (e.m k * ·) (hk h)

structure Addition (R : S.Run T L) (c : Cut) (G : ℝ → ℝ) where
  rawSource : Source P
  ok : supplied R c G rawSource
  key : Type
  [finite : Fintype key]
  err : key → Correction R c G

attribute [local instance] Addition.finite
namespace Addition

def value (a : Addition R c G) : signal L R.Data :=
  raw R a.rawSource + ∑ t, (a.err t).term

omit [Finite X] [Nonempty X] in
theorem typed (a : Addition R c G) :
    ∀ᶠ k : L.ι in L.U, (R.env k).Typed c.I (a.value k) := by
  filter_upwards [raw_typed R a.ok,eventually_all.mpr fun t => (a.err t).typed] with k ha he
  intro x y h
  simp only [value,Pi.add_apply,Finset.sum_apply,ha h]
  exact congrArg (_ + ·) (sum_congr rfl (fun t _ => he t h))

variable [Profiles]
set_option maxHeartbeats 850000 in
theorem has (a : Addition R c G) (hg : Radial 0 G)
    {W : World L.series} {z : W.Val R.Data} (hz : W.Sees (cap R) z) :
    W.Has (L.view c .id 0 G) (fun k w => a.value k (z k w)) := by
  let e (t : a.key) : W.Val L.R := fun k w => (a.err t).term k (z k w)
  have ht : ∀ t, W.Has (L.view c .id 0 G) (e t) := fun t =>
    error_available R hz hg _ _ (a.err t).f (a.err t).val (a.err t).nonneg
      (a.err t).page (a.err t).tap (hz.assigns.typed (a.err t).localMap) (a.err t).free
  have h := (raw_has R hz hg a.ok).add (World.has_sum (d := univ) (x := e) (fun t _ => ht t))
  have eq : (fun k w => a.value k (z k w)) =
      ((fun k w => raw R a.rawSource k (z k w)) + ∑ t, e t : W.Val L.R) := by
    funext k w
    simp only [value,Pi.add_apply,Finset.sum_apply,e]
  rw [eq]
  exact h

theorem supply {I : Type} [Fintype I] (G : I → ℝ → ℝ)
    (a : ∀ i, Addition R c (G i)) (hg : ∀ i, Radial 0 (G i)) :
    layer R.env c 0 G (fun i => (a i).value) ≤ cap R := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact (sees_layer (fun i => (a i).typed)).mpr
    ⟨hz.assigns,fun i => (a i).has (hg i) hz⟩

end Addition
end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Addition.supply

namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter NumberField
open scoped Classical BigOperators
variable {E X D : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Finite X] [Nonempty X]
  [Fintype D] [DecidableEq D] {A : Env X} (U : Common E) (P : Mux E A Unit D 1)
  {κ : ℝ} {hk : 0 < κ} {Y : Joint.Rows E A}

/-- A common block decomposition and the real energy estimates
    suffice for the window comparison. The matrix groupings may
    depend on the place and the scale. -/
theorem batch_target (f : ℕ → ℝ → ℝ) (G : Plan E A)
    (hp : G.rest.Pure) (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ g : Factor, ∃ R : Routing (P.grid g n),
        ∀ ε : ℝ, 0 < ε → ∃ ρ : InfinitePlace E → Routing.Radii (P.grid g n),
          ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧ ∃ Q : R.Batch κ T C u ρ,
          Q.Charges U ε ∧ Q.Height U V
            ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
              (G.budget κ f + κ * (Y.test hk).fee + δ + Y.archDebt)) ε) :
    Target U.P f G Y hk := by
  apply routed_target U P f G hp hm
  intro V hV δ hδ
  obtain ⟨n,hn⟩ := h V hV δ hδ
  refine ⟨n,?_⟩
  intro g
  obtain ⟨R,hR⟩ := hn g
  refine ⟨R,?_⟩
  intro ε he
  obtain ⟨ρ,hρ⟩ := hR ε he
  exact Routing.local_of_certified U R he (Routing.Batch.certified U V _ ε hρ)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.batch_target

/- Using the ideal rectangular profile costs only the error of the
   specific slot. The original depth need not fill the rectangle at
   either endpoint. No log-integrability of the absolute profiles
   themselves is required. -/
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade MeasureTheory
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

def clip (a : ℝ) (F G : ℝ → ℝ) (r : ℝ) := min (G r) (a + F r)

theorem clip_radial {a : ℝ} {F G : ℝ → ℝ} (ha : 0 ≤ a) (hf : Radial 0 F)
    (hg : Radial 0 G) : Radial 0 (clip a F G) := by
  change Radial 0 (fun r => min (G r) (a + F r))
  simpa only [add_zero,min_eq_left ha] using hg.inf₂ ((Radial.const a).add hf)

theorem clip_defect [L.WindowLaws] (c : Cut) {a : ℝ} {F G H : ℝ → ℝ}
    (ha : 0 ≤ a) (hf : Window 0 F) (hh : Window 0 H) (hg : Radial 0 G)
    (he : ∀ r, 0 < r → G r ≤ a + H r) :
    (L.view c .id 0 G).defect (L.view c .id 0 (clip a F G)) ≤
      const L.U (c.J.mass * ∫ r, |F r - H r| ∂logHaar) := by
  have hc := clip_radial ha hf.toRadial hg
  have hi : Integrable (fun r => F r - H r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hh.logIntegrable
  have hle : ∀ᵐ r ∂logHaar, max (G r - clip a F G r) 0 ≤ |F r - H r| := by
    refine logHaar_ae_pos.mono fun r hr => max_le ?_ (abs_nonneg _)
    unfold clip
    rcases le_total (G r) (a + F r) with ht|ht
    · rw [min_eq_left ht,sub_self]
      exact abs_nonneg _
    · rw [min_eq_right ht]
      linarith only [he r hr,neg_le_abs (F r - H r)]
  have hp : Integrable (fun r => max (G r - clip a F G r) 0) logHaar := by
    refine hi.abs.mono' ((hg.measurable.sub hc.measurable).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [hle] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact hr
  rw [L.view_defect hg hc hp,Shape.card_id,Nat.cast_one,one_mul,const_le]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hp hi.abs hle) measureReal_nonneg

variable [Profiles]
theorem ideal_slot (i : D) (j : Fin N) (a : P.Piece i)
    {G : ℝ → ℝ} (hg : Radial 0 G)
    (hs : ∀ r, 0 < r → G r ≤ (S.port T i).level j + S.target i j r)
    (hn : ∀ r, 0 < r → G r ≤ P.level S.h T ⟨i,j.castSucc,a⟩) :
    ((L.view (P.win i).cut .id 0 G).read (raw R (.slot i j a))).UB
      (cap R) (const L.U (S.slotErr T false i j)) := by
  let F := clip ((S.port T i).level j) (S.depth T false i j) G
  have ha := (R.ok.port i).level j
  have hf : Radial 0 F := clip_radial ha (R.ok.window false i j).toRadial hg
  have hq : supplied R (P.win i).cut F (.slot i j a) :=
    ⟨rfl, slot_depth R i j (fun r _ => min_le_right ..),
      fun r hr => (min_le_left ..).trans (hn r hr)⟩
  have hp : ((L.view (P.win i).cut .id 0 F).read (raw R (.slot i j a))) ≤ cap R := by
    refine Read.le_iff.mpr fun W z hz => (World.sees_read (raw_typed R hq)).mpr ?_
    exact ⟨hz.assigns, raw_has R hz hf hq⟩
  have ht : Window 0 (S.target i j) := (P.band i j).window_lid ..
  exact ((Probe.read_ub (raw_typed R hq) _ _).mono le_rfl hp).weaken
    (clip_defect (P.win i).cut ha (R.ok.window false i j) ht hg hs)

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.ideal_slot

namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

/-- Introduce all the ideal readings before the cascade. Their
    total fee is bounded by the sum of the slot errors. -/
theorem cover_readings {I : Type} [Fintype I]
    (q : I → Read L.series R.env) (e : I → ℝ)
    (h : ∀ i, (q i).UB (cap R) (const L.U (e i))) :
    ∃ W : Read L.series R.env, W.UB (cap R) (const L.U (∑ i, e i)) ∧
      cap R ≤ W ∧ ∀ i, q i ≤ W := by
  refine ⟨cap R ⊔ univ.sup q, ?_, le_sup_left,fun i =>
    (Finset.le_sup (f := q) (mem_univ i)).trans le_sup_right⟩
  rw [map_sum]
  exact ((Read.ub_finset_sup (d := univ) fun i _ => h i).sup_left (cap R)).mono le_rfl
    (sup_le le_rfl (Finset.sup_le fun _ _ => le_rfl))

theorem cascade_wide [L.WindowLaws] [Bose] (W : Read L.series R.env)
    {δ : ℝ} (hW : W.UB (cap R) (const L.U δ)) {y : Signal R} {I : Type} [Fintype I] (f : I → D)
    {n : ℕ} {B u ε : ℝ} (c : Sector)
    (z : I → Column (n+1) 0 u B) (x : I → ℕ → signal L R.Data)
    (hx : ∀ j, j ≤ n → typed R.env (.full c) (fun i => x i j))
    (htail : layer R.env (.full c) 0 (fun i => (z i).G n) (fun i => x i n) ≤ W)
    (step : ∀ j, j < n → Edge W (.full c) 0 (fun i => (z i).F (j+1))
      (fun i => (z i).G (j+1)) (fun i => (z i).G j)
      (fun i => x i (j+1)) (fun i => x i j))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (hp : ∀ i, 0 < (z i).d 0 + (z i).δ 0)
    (h : ∀ i, (z i).H * (z i).r₀ ≤ (z i).d 0 + (z i).δ 0)
    (hh : ∀ i, (z i).H = Mux.height S.h T)
    (w : I → ∀ j, R.Data j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((z i).d 0 + (z i).δ 0) / L.b k)))
    (hw : ∀ i, ∀ᶠ j in L.U, (R.env j).Typed c (w i j) ∧
      ∀ r, w i j r ∈ (L.lab j.1).S j.2 ∧ L.red j (w i j r) = x i 0 j r)
    (hy : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (f i) j.1)
    (ht : ∀ i, toll L c (z i).base ≤ excess R (f i))
    (he : ∑ i, (4*((n+1 : ℕ):ℝ)*B*u -
      c.mass * (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)) ≤ ε) :
    Packet R y f (ε + δ) := by
  have hl := realizes_layer z hp h hh (hx 0 (by omega)) w g hg hw
  refine ⟨_,hl.congr ?_,((Cascade.path W (.full c) z x hx htail step hu hu' hb).trans hW).weaken ?_⟩
  · filter_upwards [eventually_all.mpr hy] with j hj
    simp_rw [hj]
  · rw [sum_add_distrib,← map_sum,add_assoc,map_add (const L.U) ε δ]
    exact add_le_add (sum_le_sum (fun i _ => ht i))
      (add_le_add (const_le.mpr he) le_rfl)

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.cascade_wide
