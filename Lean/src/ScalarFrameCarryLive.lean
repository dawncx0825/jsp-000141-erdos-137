import ScalarFrameCarryPortable
import ScalarFrameCarryLiteral
import ScalarFrameCarryPaired

namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}




namespace Verified
variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
  (C : Q → Circuit K P n e weight I d T J)
  (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
  (hh : ∀ q, 0 ≤ H q) (hs : 0 ≤ ℓ)

include ht hh hs in
theorem assemble_portable {σ : ℝ} (hσ : 0 ≤ σ) (hH : ∀ q, σ ≤ H q)
    (Y : Q → P → ℝ) (hY : ∀ q l, 0 ≤ Y q l)
    (hy : ∀ q l t i, Within b (Y q l) (x q l t i))
    (s : Finset Q) :
    ∃ F : Fleet A x e H weight I d T J s, Robust F.work ∧ Verified F C ∧
      Carry.Portable F.work σ ∧
      F.work.err ≤ ∑ q ∈ s, (gateCount (C q):ℝ) * rate (Nat.card (Fin n × S))
        (levelTop (H q) (d+T.card)) ((C q).width b (Y q) ℓ) ℓ ∧
      ∀ q ∈ s, ∀ t i, Within b ((C q).width b (Y q) ℓ) (F.out q t i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fleet.empty A x e H weight I d T J,Robust.start K A,?_,Carry.Portable.start K A σ,?_,by simp⟩
    · intro _ _ _ _ _ _ _ h
      exact (notMem_empty _ h).elim
    rw [sum_empty]
    exact le_rfl
  | @insert q s hq ih =>
    obtain ⟨F,hrob,hv,hp,he,hf⟩ := ih
    let R := (C q).run b (hh q) hs (through_typed (ht q) F.work)
    refine ⟨F.append b q (C q) (hh q) hs (ht q),hrob.join
      (robust_run b (hh q) hs (C q) (through_typed (ht q) F.work)), append b C ht hh hs F hv q,
        hp.join (Carry.Portable.run b _ (hh q) hs hσ (hH q) (C q) (through_typed (ht q) F.work)),?_,?_⟩
    · rw [sum_insert hq]
      exact add_le_add ((C q).error_bound b (hh q) hs (hY q) (through_typed (ht q) F.work)
        (fun l t => hy q l (F.work.proj t)) le_rfl le_rfl) he
    intro z hz t i
    change Within b ((C z).width b (Y z) ℓ)
      ((if z = q then R.out t else F.out z (R.work.proj t)) i)
    by_cases h : z = q
    · subst z
      rw [ite_eq_left rfl]
      exact (C q).output_bound b (hh q) hs (hY q) (through_typed (ht q) F.work)
        (fun l t => hy q l (F.work.proj t)) t i
    rw [ite_eq_right h]
    exact hf z ((mem_insert.mp hz).resolve_left h) _ i
end Verified

end
end Erdos137.Scalar.Frame.Cold.Prior

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


open Jets
variable {K P : Type} [Field K] [NumberField K] {n N : ℕ}
    {e h u : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    [Finite F] [IsDomain R]
    {Q Z X : Type} [Fintype Q] [Fintype Z] [Finite X] [Nonempty X]
    {A₀ : Env X} {x : Q → P → X → Vec K n} {H : Q → ℝ}
    {Y : Type} [Finite Y] [Nonempty Y] {U : Env Y}

namespace Model
variable (M : P → MatrixAt K n) (A : Model K n δ R F)
    (B : Factory K Z Q n e H weight I 0 T J)
    (fleet : Fleet A₀ x e H weight I 0 T J univ)
    [NeZero n] (q : Q) (hN : 0 < N) (g : Gradient)
    (value : Y → fleet.work.Y)
    (clean : Y → Fin N → F)
    (hot : g.base+u ≤ H q) (spare : u + g.depth*g.slack ≤ g.bonus)
    (width : g.step*N = g.span)

def liveChannel : Column Y where
  R := R
  F := F
  s := A.s
  g := g
  C := J
  n := N
  pos := hN
  h := u
  t := H q
  hot := hot
  spare := spare
  width := width
  raw y := A.extraction N (fleet.out q (value y))
  clean := clean

theorem live_paired (hf : Verified fleet (start M B δ).D) (p : Ramp L.series U)
    (hr : ∀ (W : World L.series) (z : W.Val (fun _ => Y)), W.Sees (p.read g.span) z →
      W.Sees ((fleet.work.aux.scale 1).read L) (fun i w => value (z i w)))
    (ht : ∀ (W : World L.series) (z : W.Val (fun _ => Y)), W.Sees (p.read g.span) z →
      ∃ c : Chart M A (W:=W)
        (fun l i w => x q l (fleet.work.proj (value (z i w))))
        (H q) g N hN (B.D q) N,
        c.pure = (fun i w => clean (z i w))) :
    (liveChannel A fleet q hN g value clean hot spare width).Paired p := by
  intro W z hz
  obtain ⟨c,hc⟩ := ht W z hz
  have hw := A.descends M (C:=B.D q) (hf L W (fun i w => value (z i w)) (hr W z hz) q (mem_univ _)) N
  have hd := c.recover _ hw
  rw [hc,show levelTop (H q) 0 = H q by simp [levelTop]] at hd
  exact ⟨c.D,c.finite,c.p,c.tuple,hd⟩

end Model

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



open Jets
namespace Twin
variable {R : Shadow.Stage K P.env} (t : Twin (P.join R) Q L e)
    {I J Q₀ : Type} [Fintype J] [Fintype Q₀] {n : ℕ}
    (C : Context K J) (hn : 0 < n) (d : J → ℕ) {u : Fin n → ℕ} {H : ℝ}
    {S : Sector} {x : P.Y → Q₀ → Vec K n} (hx : P.env.Typed S x)
    (r : I → Column t.q.work.Y)

theorem literal_extended (h : C.Moduli d u) (hu : ∀ j, u j ≠ 0)
    (ht : ∀ i, (r i).h = H) (q : I → Q₀)
    (hr : ∀ i z z', C.reduce hn d (x (R.proj (t.q.work.proj z)) (q i)) =
      C.reduce hn d (x (R.proj (t.q.work.proj z')) (q i)) → (r i).raw z = (r i).raw z') :
    t.Literal r (extendRead R ((P.aux + outputs (Context.ask K Q₀ n S u H) hx).read L)) := by
  intro W z hz
  erw [extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => R.loc),
    Test.read_add,World.sees_sup] at hz
  refine ⟨(sees_steps P R).mpr ⟨hz.1.2.1,hz.2⟩,fun i => ?_⟩
  rw [ht]
  exact (C.read_ask hn d hx h hu hz.1.2.2 (q i)).of_factors
    (.of_forall fun _ _ _ he => hr i _ _ he)
end Twin

variable {D ι S₁ : Type} [Fintype ι] [Fintype S₁]
  {n k : ℕ} {J : Sector} {weight : D → ℝ} {I : D → Fin n → Sector}
  {T : Finset D} {H : ι → ℝ} {η : ℝ}
  {x : ι → D → X → Vec K n}

theorem launch_fleet (F : Factory K S₁ ι n η H weight I k T J)
    (hx : ∀ q l i, A.Typed (I l i) (fun t => x q l t i))
    (hs : 0 ≤ s) (hu : ∀ q, s ≤ H q) :
    ∃ y : Fleet A x η H weight I k T J univ, Robust y.work ∧ Verified y F.D ∧
      Portable y.work s ∧ y.work.err ≤ F.allowance x ∧
      ∀ q ∈ univ, ∀ z i, Within F.b (F.size x q) (y.out q z i) :=
  Verified.assemble_portable F.b F.D hx F.pos F.slack hs hu
    (fun q l => radius F.b (x q l)) (fun _ _ => radius_nonneg ..)
    (fun q l => Shadow.fits F.b (x q l)) univ

open Profile
variable [Profiles] [Bose] [Degree.SegreTheory]
  {B₀ : WindowPrice.System K} {I₀ : Type} [Fintype I₀]
  (y : Fleet A x η H weight I k T J univ)
  (u : I₀ → Query K (ι → Vec K n) J) {M δ : ℝ}

theorem initial_opening
    (h : GoodOpening B₀ y.work (y.work.aux + outputs u (vector_typed y)) s M δ) :
    Opening B₀ ((page y 0 0).marker + outputs u (page y 0 0).typed)
      ((page y 0 0).base + M - δ) := by
  change Opening B₀ ((0 : Test K A).pull y.work.loc + y.work.aux + outputs u (vector_typed y))
    (y.work.base + 0 + M - δ)
  rw [map_zero,zero_add,add_zero]
  exact h.opening

theorem initial_net
    (h : GoodOpening B₀ y.work (y.work.aux + outputs u (vector_typed y)) s M δ) :
    M - δ ≤ (page y 0 0).net B₀ u := by
  unfold Page.net
  linarith only [(initial_opening y u h).price]

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
