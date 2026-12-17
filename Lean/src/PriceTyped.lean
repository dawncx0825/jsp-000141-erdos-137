import PricePrior

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice Real Finset
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles

variable {E X Y : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {v : FinPlace E} {κ : ℝ} {T U T' U' : Test E A} {c e : ℝ}

def WarmUB (v : FinPlace E) (κ : ℝ) (T U : Test E A) (c : ℝ) : Prop :=
  ∀ L : ScaledModel v κ, (T.read L).UB (U.read L) (Asymptotic.const L.U c)

theorem WarmUB.cost (h : WarmUB v κ T U c) (P : WindowPrice.System E) (hk : 0 < κ) :
    (P.W v κ).cost T ≤ (P.W v κ).cost U + c :=
  (P.W_transfer v hk).cost_le_of_ub h

theorem WarmUB.pull (h : WarmUB v κ T U c) {f : Y → X} (hf : B.Local A f) :
    WarmUB v κ (T.pull hf) (U.pull hf) c := by
  intro L
  rw [Test.read_pull,Test.read_pull]
  exact Read.UB.comap (.of_forall fun _ => hf) (h L)

theorem WarmUB.sum {α : Type*} {S : Finset α} {T U : α → Test E A} {c : α → ℝ}
    (h : ∀ i ∈ S, WarmUB v κ (T i) (U i) (c i)) :
    WarmUB v κ (∑ i ∈ S, T i) (∑ i ∈ S, U i) (∑ i ∈ S, c i) := by
  intro L
  rw [Test.read_sum,Test.read_sum,map_sum]
  exact Read.ub_finset_sup fun i hi => h i hi L

theorem WarmUB.add (h : WarmUB v κ T U c) (h' : WarmUB v κ T' U' e) :
    WarmUB v κ (T + T') (U + U') (c + e) := by
  intro L
  rw [Test.read_add,Test.read_add,map_add]
  exact (h L).sup (h' L)

theorem WarmUB.above (h : WarmUB v κ T U c) (V : Test E A) :
    WarmUB v κ (V + T) (V + U) c := by
  intro L
  rw [Test.read_add,Test.read_add]
  exact (h L).sup_left _

theorem WarmUB.trans (h : WarmUB v κ T U c) (h' : WarmUB v κ U U' e) :
    WarmUB v κ T U' (c + e) := by
  intro L
  rw [map_add]
  exact (h L).trans (h' L)

theorem WarmUB.sub (h : WarmUB v κ (U + T) U c) (hl : U ≤ U') :
    WarmUB v κ (U' + T) U' c := by
  obtain ⟨V,rfl⟩ := exists_add_of_le hl
  rw [add_comm U V,add_assoc]
  exact h.above V

variable [IsGalois ℚ E] {d : ℕ} {P : Prism v.resPrime E} {t : ℝ}

theorem first_ub (I : Sector) (x : X → 𝓞 E) (hP : P.Lifts) (hk : 0 < κ) (D : Band)
    (S : Finset (Branch E d)) (ht : 0 ≤ t)
    (hh : pairs P S (realSlot v) (fun _ => 1) ≤ D.lo*t) :
    WarmUB v κ (firstWindows I D t x S v hk) 0
      (I.mass * (massOrder S (fun _ => 1) * (D.len*t) - D.width * pairs P S (realSlot v) (fun _ => 1))) := by
  intro L
  obtain ⟨b,T,h,he,hs,hn⟩ := available (Erdos364.Relative.available_fixed v P hP)
    L hk (D.hi*t) d 2
  have hf := Strip.rect_flat (b:=b) ht he
  have hg : (Strip.rect b D t).High D (pairs P S (realSlot v) (fun _ => 1)) := by
    refine ⟨hf.onBand,fun r hr => ?_⟩
    rw [hf.of_mem hr]
    exact hh.trans (mul_le_mul_of_nonneg_right hr.1 ht)
  let J := assembled T I S (realSlot v) (fun _ => 1) (Strip.rect b D t)
  have ub : (J.read (fun i y => T.global i (x y))).UB
      ((⊥ : BProbe L.series I T.X).read (fun i y => T.global i (x y)) : Read L.series (fun _ => Env.atom I X))
      (scale L.U I (J.defect ⊥)) := by
    rw [scale_defect]
    exact Probe.read_ub atom_typed ..
  rw [read_bot,defect_bot] at ub
  unfold J at ub
  rw [assembled_cap T I (fun i _ => (Nat.le_of_lt_succ i.1.isLt).trans hs) (fun _ _ => hn)
    (fun _ _ => one_pos) (realSlot_inj v).injOn hg,hf.area,scale_apply] at ub
  rw [Test.read_zero]
  exact ub.mono (firstWindows_le hk I D t x S h hs hf) le_rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.first_ub


namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice Real Finset
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles

variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} {I : Sector} {A : Env X} {x : X → 𝓞 E} (hx : A.Typed I x)
  {N k d : ℕ} [NeZero N] {t : ℝ} {α : Type} {S : Finset α}
  {P : Prism v.resPrime E}

def typedWindows (D : Band) (t : ℝ) (Z : Finset (Branch E d)) (v : FinPlace E)
    (hk : 0 < κ) : Test E A :=
  ∑ i ∈ Z, Test.win (Win.marker I (fun y => i.2 • x y) (hx.post (fun z => i.2 • z)))
    (D.scale (freq v κ i.1.val) (freq_pos hk)) t

def typedPrefix (t : ℝ) (N : ℕ) : Test E A := Test.tap ⟨.full I,x,hx,N⟩ t

omit [NumberField E] [Finite X] [Nonempty X] in
include hx in
theorem range_local : A.Local (Env.atom I (Set.range x)) (Set.rangeFactorization x) :=
  Env.local_atom.mpr fun _ _ h => Subtype.ext (hx h)

theorem windows_pull (D : Band) (t : ℝ) (Z : Finset (Branch E d)) (v : FinPlace E)
    (hk : 0 < κ) :
    (firstWindows I D t (Subtype.val : Set.range x → 𝓞 E) Z v hk).pull (range_local hx) =
      typedWindows hx D t Z v hk := by
  rw [firstWindows,map_sum,typedWindows]
  refine sum_congr rfl fun i _ => ?_
  rw [Test.win,Test.pull_run]
  rfl

theorem prefix_pull (t : ℝ) (N : ℕ) :
    (tapPrefix I t (Subtype.val : Set.range x → 𝓞 E) N).pull (range_local hx) =
      typedPrefix hx t N := by
  rw [tapPrefix,Test.tap,Test.pull_run]
  rfl

variable [IsGalois ℚ E]

theorem typed_first_ub (hP : P.Lifts) (hk : 0 < κ) (D : Band)
    (Z : Finset (Branch E d)) (ht : 0 ≤ t)
    (hh : pairs P Z (realSlot v) (fun _ => 1) ≤ D.lo*t) :
    WarmUB v κ (typedWindows hx D t Z v hk) 0
      (I.mass * (massOrder Z (fun _ => 1) * (D.len*t) - D.width * pairs P Z (realSlot v) (fun _ => 1))) := by
  have h := (first_ub I (Subtype.val : Set.range x → 𝓞 E) hP hk D Z ht hh).pull (range_local hx)
  rwa [windows_pull,map_zero] at h

theorem typed_grid_ub (hP : P.Lifts) (hk : 0 < κ)
    (W : Band) (hw : W.hi ≤ v.resPrime.val * W.lo)
    (D : α → Band) (Z : α → Finset (Branch E d))
    (hu : ∀ i ∈ S, D i ≤ W)
    (hd : (S : Set α).Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j))
    (ht : 0 ≤ t) (hn : v.resPrime.val^k ∣ N)
    (hh : ∀ i ∈ S, pairs P (Z i) (realSlot v) (fun _ => 1) +
      prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k ≤ (D i).lo * t)
    (Y : Test E A) (hy : ∀ i ∈ S, typedWindows hx (D i) t (Z i) v hk ≤ Y) :
    WarmUB v κ (Y + typedPrefix hx t N) Y
      (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, (D i).width * prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k)) := by
  let f := (Subtype.val : Set.range x → 𝓞 E)
  let R := fun i => firstWindows I (D i) t f (Z i) v hk
  have hR (i) (hi : i ∈ S) : R i ≤ ∑ j ∈ S, R j := by
    rw [← add_sum_erase S R hi]
    exact le_self_add
  have h : WarmUB v κ ((∑ i ∈ S, R i) + tapPrefix I t f N) (∑ i ∈ S, R i)
      (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, (D i).width * prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k)) :=
    fun L => warm_grid_ub I f L hP hk W hw D Z hu hd ht hn hh _ hR
  intro L
  have h' := ((h.pull (range_local hx)) L).sup_left (Y.read L)
  simp only [map_add,map_sum,R,f,windows_pull hx,prefix_pull hx,Test.read_add,Test.read_sum] at h'
  have hle : (S.sup fun i => (typedWindows hx (D i) t (Z i) v hk).read L) ≤ Y.read L := by
    refine Finset.sup_le fun i hi => ?_
    obtain ⟨V,hV⟩ := exists_add_of_le (hy i hi)
    rw [hV,Test.read_add]
    exact le_sup_left
  rwa [← sup_assoc,sup_eq_left.mpr hle,← Test.read_add] at h'

end
end Erdos137.Price
#print axioms Erdos137.Price.typed_first_ub
#print axioms Erdos137.Price.typed_grid_ub
