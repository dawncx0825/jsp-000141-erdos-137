import PricePriorEmission
import PricePriorShadow

/- Physical frequency scaling is independent of the model used to read the test.
   Lowering the requested gate depth preserves every leaf and margin bound. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {a H : ℝ} {p : Padding}

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable [IsGalois ℚ E] [IsTotallyComplex E]
  {M N Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  (B : Signals I E N Z G) (cmd : B.Commands)

theorem active_read_any (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => B.S))
    (hx : W.Sees ((((B.read hζ V U fee D A cmd).neutral).scale a).read L) x)
    (j : B.J) (i : I) (l : Parts N Z) (r : Fin (Calendar.batch G))
    (g : Gal(E/ℚ)) (u : ↥A.m.s) (hm : u ∈ A.m.active ((D i).V l) g) :
    let C := B.C (j,i,l)
    PaddedRead L W (C.I r) (Calendar.pad G) ((A.m.band u).scale (portion l * B.κ)
      (mul_pos (portion_pos l) B.hk)) g (a*B.H) (fun k w => C.signal r (x k w)) := by
  intro C
  let P := Up.live A.m (cells (J:=B.J) hζ V fee D)
  let id : {y // P y} := ⟨(j,i,l),⟨⟨g,⟨u,hm⟩⟩⟩⟩
  let k : A.m.Marked ((D i).V l) := ⟨g,⟨u,hm⟩⟩
  let b := A.m.listMap ((D i).V l)
  let batches := groups A.m (cells (J:=B.J) hζ V fee D) Up.factor B.C B.H Up.factor_pos B.hk
    (Calendar.batch_pos G) (Y:=fun y => B.Y y.1 y.2.1 y.2.2) (fun y => B.nonneg _ _ _)
  change W.Sees (((((catalog P batches (Calendar.pad G) cmd.rest).test + cmd.base)).scale a).read L) x at hx
  rw [map_add,Test.read_add,World.sees_sup] at hx
  have hh := catalog_read P batches cmd.rest id hx.1
  have he := batch_read (batches id) r (b.symm k) hh
  let h : 0 < portion l * B.κ := mul_pos (portion_pos l) B.hk
  change PaddedRead L W (C.I r) (Calendar.pad G) ((A.m.band (b (b.symm k)).2.val).scale _ h)
    (b (b.symm k)).1 (a * B.H) (fun k w => C.signal r (x k w)) at he
  rw [b.apply_symm_apply] at he
  exact he

end
end Erdos137.Scalar.Frame.Cold

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up
open scoped Classical BigOperators
noncomputable section
variable {K P : Type} [Field K] [NumberField K] {v : FinPlace K} {κ κ₀ : ℝ}
  {L : ScaledModel v κ₀} {W : World L.series} {n : ℕ}

variable {e h H : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {x : P → Fin n → Observation W} {d : ℕ} {S : Finset P} {J : Sector} {y : Observation W}

theorem Branch.emission_any [L.WindowLaws] (g : Gal(K/ℚ)) (Q : P → Prop) (p : Padding)
    (B : Band) (hk : 0 < κ) (he : e < 1) (hw : ∀ l, 0 < weight l)
    (ha : ∀ l, Q l → ∀ r, PaddedRead L W (I l r) p
      (B.scale (weight l * κ) (mul_pos (hw l) hk)) g H (x l r))
    (ht : ∀ l r, W.Typed (I l r) (x l r)) (hf : ∀ l r, W.At 0 (x l r))
    (hh : ∀ l d, weight l = 1/(2:ℝ)^d → p.z ≤ (1-e)^d ∧ levelTop h d ≤ H)
    (b : Branch W e weight I x h d S J y)
    {D : Band} (hc : tight e d (B.scale κ hk) D) :
    Emits L W g⁻¹ J D (countAt Q S) (levelTop h d) y := by
  induction b generalizing D with
  | @leaf d l r hw' =>
    by_cases hq : Q l
    · rw [show countAt Q {l} = 1 by rw [countAt,filter_true_of_mem (by simpa using hq),card_singleton]]
      exact (ha l hq r).emits (hh l d hw').2 (tight_fit hk (hw l) p hc hw' (hh l d hw').1)
    rw [show countAt Q {l} = 0 by rw [countAt,filter_false_of_mem (by simpa using hq),card_empty]]
    exact .idle (ht l r) (hf l r)
  | gate a he' hd _ _ ht' hc' ih ik =>
    rw [count_split _ _ _ hd]
    refine .gate ?_ ?_ ht' hc'
    · intro i
      rw [← level_step]
      exact ih i (tight_step hc a he' he)
    intro i
    rw [← level_step]
    exact ik i (tight_step hc a he' he)
  | add _ _ ih ik => exact .add (ih hc) (ik hc)
  | smul _ z ih => exact .smul (ih hc) z
  | tap hy => exact .tap hy

end
end Erdos137.Scalar.Frame.Cold

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open Erdos137.Price
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M N Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  (B : Signals I E N Z G) (cmd : B.Commands)
  {v : FinPlace E} {a : ℝ} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def PacketBranchAny (x : W.Val (fun _ => B.S)) (j : B.J) (i : I)
    (e h : ℝ) (J : Sector) (y : Observation W) : Prop :=
  Branch W e (fun l : Parts N Z => portion l)
    (fun l => (B.C (j,i,l)).I) (fun l r k w => (B.C (j,i,l)).signal r (x k w))
    h 0 univ J y

theorem packet_marker_any [L.WindowLaws] (x : W.Val (fun _ => B.S))
    (hx : W.Sees (((B.read hζ V U fee D A cmd).neutral.scale a).read L) x)
    (j : B.J) (i : I) (g : Gal(E/ℚ)) (u : ↥A.m.s)
    {e h : ℝ} {J : Sector} {y : Observation W}
    (he : e < 1) (hh : ∀ l : Parts N Z, ∀ d : ℕ, portion l = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop h d ≤ a*B.H)
    (hb : PacketBranchAny B (W:=W) x j i e h J y) :
    Emits L W g⁻¹ J ((A.m.band u).scale B.κ B.hk) (A.orders i g u) h y := by
  let Q (l : Parts N Z) := u ∈ A.m.active ((D i).V l) g
  have heq : A.orders i g u = countAt Q univ := by
    unfold Arrangement.orders countAt
    apply congrArg Finset.card
    ext l
    simp [Q]
  rw [heq]
  have h0 : levelTop h 0 = h := by simp [levelTop]
  refine Eq.mp (congrArg (fun t => Emits L W g⁻¹ J ((A.m.band u).scale B.κ B.hk) (countAt Q univ) t y) h0) ?_
  exact Branch.emission_any g Q (Calendar.pad G) (A.m.band u) B.hk he
    portion_pos
    (fun l hl r => active_read_any hζ V U fee D A B cmd L W x hx j i l r g u hl)
    (fun l r => hx.assigns.typed (.of_forall fun _ => (B.C (j,i,l)).typed r))
    (fun l r => hx.assigns.zero.map (fun _ => (B.C (j,i,l)).signal r))
    hh hb (tight_root e _)

end
end Erdos137.Scalar.Frame.Cold

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)

local notation "C" => loaded B F V hV

variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))
  {v : FinPlace K} {α : ℝ} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}


theorem branch_any (hf : fixed B f)
    (haux : ∃ R : Test K (C).env, cmd.rest = auxiliary B F V hV + R)
    (x : W.Val (fun _ => V.Y))
    (hx : W.Sees ((((C).read hζ Y U fee D A cmd).neutral.scale α).read L) x)
    (j : B.J) (i : I) (r : Fin (Calendar.batch G)) :
    PacketBranchAny (C) (W:=W) x j i e (α*H (j,i)) J
      (fun l w => vector B F V (j,i) (x l w) r) := by
  have he : ∃ R : Test K (C).env, ((C).read hζ Y U fee D A cmd).neutral = auxiliary B F V hV + R := by
    obtain ⟨R,hr⟩ := haux
    simp only [Signals.read,Signals.scheduledPlan,nowPlan,pool,show_catalog,hr,add_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨R,hr⟩ := he
  erw [hr,map_add,Test.read_add,World.sees_sup] at hx
  have hz := (F.work.join_seen V x hx.1).1
  have hi : (fun l => ((C).C (j,i,l)).I) =
      (fun l : Parts N Z => fun _ : Fin (Calendar.batch G) => f l) := by
    funext l s
    exact hf j i l s
  unfold PacketBranchAny
  rw [hi]
  exact F.ok L W _ hz (j,i) (mem_univ _) r

end
end Erdos137.Scalar.Frame.Cold.Shadow

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)



local notation "C" => loaded B F V hV

variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))
  {v : FinPlace K} {α : ℝ} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}


open Real
attribute [local instance] Erdos137.Relative.Joint.allProfiles
omit [Fintype I] [IsGalois ℚ K] [IsTotallyComplex K] in
theorem emit_sum_any {R : Type} [Fintype R] {τ : Gal(K/ℚ)} {m : ℕ} {D : Band}
    {u : ℝ} (p : R → 𝓞 K) (y : R → Observation W)
    (hy : ∀ r, p r ≠ 0 → Emits L W τ J D m u (y r)) :
    Emits L W τ J D m u (fun l w => ∑ r, p r * y r l w) := by
  generalize (univ : Finset R) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .tap World.hasTapMod_zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    by_cases h0 : p i = 0
    · simpa only [h0,zero_mul,zero_add] using ih
    exact .add (.smul (hy i h0) (p i)) ih

set_option maxHeartbeats 1200000 in
theorem raw_emits_any (hf : fixed B f)
    (aux : Test K (C).env) (hpure : aux.Pure)
    (haux : ∃ R : Test K (C).env, aux = auxiliary B F V hV + R)
    {u : ℝ} (hp : ∀ j, u ≤ α*H j) (he : e < 1)
    (hh : ∀ t : Parts N Z, ∀ d : ℕ, portion t = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop u d ≤ α*B.H)
    (L : ScaledModel v κ) :
    ∀ W : World L.series, ∀ x,
      W.Sees (((((C).scheduledPlan hζ Y U fee D A aux).test).scale α).read L) x →
      ∀ (j : B.J × Fin (Calendar.batch G)) i g l, 0 < A.orders i g l →
        Emits L W g⁻¹ J ((A.m.band l).scale B.κ B.hk) (A.orders i g l) u
          (fun n w => vector B F V (j.1,i) (x n w) j.2) := by
  let T : Signals.Commands (C) := ⟨∅,aux,hpure,0,0,fun _ => 0⟩
  intro W x hx j i g l _
  have hy : W.Sees ((((C).read hζ Y U fee D A T).neutral.scale α).read L) x := by
    simp only [Signals.read,T,add_zero]
    exact hx
  have h₁ := branch_any B F V hV hζ Y U fee D A T hf haux x hy j.1 i j.2
  exact packet_marker_any hζ Y U fee D A (C) T (L:=L) (W:=W) x hy j.1 i g l he hh
    (Erdos137.Taps.branch_lower h₁ (hp _))

end
end Erdos137.Scalar.Frame.Cold.Shadow

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
namespace Assembly
variable {hζ V U fee D A} {P : WindowPrice.System E} {N : ℕ}
  (p : Assembly P A G N) {v : FinPlace E}
  {κ : ℝ} (L : ScaledModel v κ)

set_option maxHeartbeats 1400000 in
theorem emitted_any {u : ℝ} (hu : u ≤ p.T) (hs : 0 < p.s) {Q₁ : Test E p.signals.env} (hq : Q₁.Pure)
    (W : World L.series) (z : W.Val (fun _ => p.signals.S))
    (hz : W.Sees (((p.signals.scheduledPlan hζ V U fee D A (p.aux Q₁)).test).read L) z)
    (g : Gal(E/ℚ)) (l : ↥A.m.s) (i : I) (hi : 0 < A.orders i g l)
    (b : p.B.J × Fin (batch G) → 𝓞 E) :
    Emits L W g⁻¹ p.J ((A.m.band l).scale p.signals.κ p.signals.hk) (A.orders i g l) u
      (fun t w => mix p.B p.F (extraStage p.B p.F p.Y p.A₁) i b (z t w)) := by
  have hx : ∀ j, u ≤ 1*p.H j :=
    fun j => by rw [one_mul];exact hu.trans (le_of_mul_le_mul_left (p.limit j) hs)
  have he (r : Parts X Z) (m : ℕ) (hm : portion r = 1/(2:ℝ)^m) :
      (Calendar.pad G).z ≤ (1-p.e)^m ∧ levelTop u m ≤ 1 * p.B.H := by
    obtain ⟨h₁,h₂⟩ := p.levels r m hm
    rw [one_mul]
    have hle : levelTop u m ≤ levelTop p.T m := mul_le_mul_of_nonneg_left hu (by positivity)
    refine ⟨h₁,hle.trans (le_of_mul_le_mul_left ?_ hs)⟩
    rw [levelTop,mul_left_comm]
    exact h₂
  let Y := extraStage p.B p.F p.Y p.A₁
  have hh := raw_emits_any p.B p.F Y (extraFlat p.B p.F p.Y p.flatY p.A₁) hζ V U fee D A
    p.hf (p.aux Q₁) (p.pure hq)
    (full_plus p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T p.U₁ Q₁)
    hx p.small he L W z (by rw [Test.scale_one]; exact hz)
  exact emit_sum_any (L:=L) (W:=W) b (fun j t w => Shadow.vector p.B p.F Y (j.1,i) (z t w) j.2)
    (fun j _ => hh j i g l hi)
end Assembly
end
end Erdos137.Price

#print axioms Erdos137.Scalar.Frame.Cold.packet_marker_any
#print axioms Erdos137.Price.Assembly.emitted_any
