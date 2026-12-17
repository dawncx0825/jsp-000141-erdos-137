import ScalarFrameCarryFamily
import ScalarFrameCarryLiteral

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow Jets
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {s : ℝ}

/-- Unpack a field gate in its original environment. The two subtrees retain
their readings and the parent supplies the mask at the actual height H,
even if its RingTree estimate is invoked at a smaller height. -/
theorem read_field_gate
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {F : Type} [Field F] [Finite F]
    {a : Angle} {n : ℕ} {H : ℝ}
    {x : X → Fin n → F} {y : Y → Fin n → F}
    {P : Shadow.Stage K (A.prod B)} {f : P.Y → Fin (2*n) → F}
    {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}
    (ht : P.env.Typed a.mid f) (hf : Fragment a P f L x y H)
    {W : World L.series} {z : W.Val (fun _ => P.Y)}
    (hz : W.Sees (background P U V) z) :
    W.Sees U (fun i w => (P.proj (z i w)).1) ∧
    W.Sees V (fun i w => (P.proj (z i w)).2) ∧
    Sample W a.mid (fun i w => f (z i w)) ∧
    W.Has (mask a.all a.mid H (Fin (2*n) → F)) (fun i w =>
      convolve (x (P.proj (z i w)).1) (y (P.proj (z i w)).2) - f (z i w)) := by
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hz
  have h := (World.sees_comap (.of_forall fun _ => P.loc)).mp h₁
  obtain ⟨hl,hr⟩ := World.sees_sup.mp h.2
  exact ⟨(World.sees_left.mp hl).2,(World.sees_right.mp hr).2,
    ⟨h₂.assigns.typed (.of_forall fun _ => ht),h₂.assigns.zero.map (fun _ => f)⟩,hf W z h₂⟩

namespace Presentation
variable {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {A : ∀ i, Env (X i)} {B : ∀ i, Env (Z i)}
    {P : ∀ i, Shadow.Stage K (A i)} {U : ∀ i, Read L.series (fun _ => B i)}
    {π₀ : ∀ i, Z i → X i}
    {Y : Type} [Finite Y] [Nonempty Y] {D : Env Y}
    {R : Shadow.Stage K D} {e : Y ≃ ∀ i, X i}
    {F : I → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {n : I → ℕ} {x : ∀ i, Z i → Fin (n i) → F i}
    {J : I → Sector} {H ε : I → ℝ}

set_option maxHeartbeats 650000 in
/-- One installation for every field tree. The raw circuit R may include
the tuple expansion. The same live variables supply both the high masks and
the low forest. Costs are stated in the units used by Mounted.Plan. -/
theorem install (p : ∀ i, Presentation (P i) L s (U i))
    (hp : ∀ i, (p i).Over (π₀ i))
    (ht : ∀ i, RingTree L (F i) (U i) (x i) (J i) (H i) (P i).base (ε i))
    (he : D.IsIso (Env.pi A) e) (hr : Reusable R L s) :
    ∃ (Q : Shadow.Stage K (Env.pi A)) (t : Twin R Q L e) (m : Twin.Mounted t s)
      (G : Forest L Q.env) (send : t.q.work.Y → ∀ i, Z i),
      Q.base = ∑ i, (P i).base ∧ Q.err = ∑ i, (P i).err ∧
      G.low - Q.base = ∑ i, (mass (J i) (n i) (F i) (H i) - ε i) ∧
      (∀ y i, π₀ i (send y i) = e (R.proj (t.q.work.proj y)) i) ∧
      (∀ (W : World L.series) (z : W.Val (fun _ => t.q.work.Y)), W.Sees m.solid.r.U z →
        W.Sees (R.aux.read L) (fun j w => t.q.work.proj (z j w)) ∧
        ∀ i, W.Sees (U i) (fun j w => send (z j w) i)) ∧
      (∀ c : I → Column t.q.work.Y, (∀ i, (c i).h = H i) →
        (∀ i y y', (c i).clean y = (c i).clean y' → x i (send y i) = x i (send y' i)) →
        t.Pure c G.observations) := by
  obtain ⟨Q,q,hq,hb,ha⟩ := pi_over p hp
  obtain ⟨t,⟨m⟩⟩ := Reusable.mount he hr q.valid
  let G : Forest L Q.env := {
    I := I
    Y := Z
    F := F
    E := B
    size := n
    b := fun i => (P i).base
    e := ε
    S := J
    top := H
    U := U
    x := x
    tree := ht
    pair := q.e
    iso := q.iso }
  have hu (W : World L.series) (z : W.Val (fun _ => Q.Y))
      (hz : W.Sees (Q.aux.read L) z) (i : I) :
      W.Sees (U i) (fun j w => q.e (z j w) i) :=
    (World.sees_pi.mp (q.seen W z hz)) i
  refine ⟨Q,t,m,G,fun y => q.e (t.q.send y),hb,ha,?_,?_,?_,?_⟩
  · change (∑ i, ((P i).base + mass (J i) (n i) (F i) (H i) - ε i)) - Q.base = _
    rw [hb,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
    ring
  · intro y i
    exact congrFun (q.over_twin hq t y) i
  · intro W z hz
    obtain ⟨h₁,h₂⟩ := Twin.retained m hz
    exact ⟨h₁,hu W _ h₂⟩
  · intro c hc hx
    exact t.clean_forest c G hu (fun i => i) hc hx

end Presentation
end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.read_field_gate
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.install
