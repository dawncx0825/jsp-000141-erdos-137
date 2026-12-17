import ScalarFramePriorSwap
import ScalarFramePriorRecover
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}
  {F : Type} [Finite F] [AddCommGroup F] {I : Sector} {t : ℝ}
  {x : X → F} {y : Y → F} {z : Z → F}

def change (y : Y → F) (z : Z → F) (w : (X × Z) × Y) := y w.2 - z w.1.2

def named (A : Env X) (x : X → F) (t : ℝ) : Read L (fun _ => A) :=
  Read.tap (up t) (fun _ => x)

theorem named_ub (hx : A.Typed I x) (ht : 0 ≤ t) :
    (named A x t (L:=L)).UB ⊥ (Asymptotic.const u (I.mass*t*log (Nat.card F))) := by
  have h := tap_raise (L:=L) hx ht
  rw [up_zero,Read.tap_zero,sub_zero] at h
  exact h

def triple (R : Read L (fun _ => A.prod B)) (C : Env Z) :
    Read L (fun _ => (A.prod C).prod B) :=
  (R.left (fun _ => C)).comap (fun _ => Robust.swap X Z Y)

theorem triple_cost (R : Read L (fun _ => A.prod B)) :
    (triple R C).cost = R.cost := by
  rw [triple,Read.cost_comap (.of_forall fun _ => Robust.swap_env A C B),Read.cost_left]

theorem triple_sees (R : Read L (fun _ => A.prod B)) {W : World L}
    {w : W.Val (fun _ => (X × Z) × Y)} (hw : W.Assigns (fun _ => (A.prod C).prod B) w) :
    W.Sees (triple R C) w ↔ W.Sees R (fun i s => ((w i s).1.1,(w i s).2)) := by
  rw [triple,World.sees_comap (.of_forall fun _ => (Robust.swap_env A C B).local),
    and_iff_right hw,World.sees_left,and_iff_right
      (hw.map (.of_forall fun _ => (Robust.swap_env A C B).local))]
  rfl

theorem backlink (hy : B.Typed I y) (hz : C.Typed I z) (ht : 0 ≤ t)
    (R : Read L (fun _ => A.prod B)) (S : Read L (fun _ => A.prod C))
    (T : Read L (fun _ => B)) (hb : T.right (fun _ => A) ≤ R)
    (h : ∀ (W : World L) (w : W.Val (fun _ => (X × Z) × Y)),
      W.Assigns (fun _ => (A.prod C).prod B) w →
      W.Sees R (fun i s => ((w i s).1.1,(w i s).2)) →
      W.At (up t) (fun i s => y (w i s).2 - z (w i s).1.2) →
      W.Sees S (fun i s => (w i s).1)) :
    S.cost + (T ⊔ named B y t).cost ≤
      R.cost + Asymptotic.const u (I.mass*t*log (Nat.card F)) := by
  let E := (A.prod C).prod B
  let D := named (A.prod C) (fun w => z w.2) t (L:=L)
  let J := triple R C ⊔ named E (change y z) t
  have hu : E.Typed I (change y z) :=
    fun _ _ e => congrArg₂ (·-·) (hy e.2) (hz e.1.2)
  have hk := ((named_ub (L:=L) hu ht).sup_left (triple R C)).cost
  rw [sup_bot_eq,triple_cost] at hk
  refine le_trans (Read.cost_decouple' (R:=J) ?_ D ?_) hk
  · refine Read.le_iff.mpr fun W w hw => World.sees_left.mpr ⟨hw.assigns,?_⟩
    obtain ⟨ha,hd⟩ := World.sees_sup.mp hw
    exact h W w hw.assigns ((triple_sees R hw.assigns).mp ha) (World.sees_tap.mp hd).2
  refine Read.le_iff.mpr fun W w hw => World.sees_right.mpr ⟨hw.assigns,World.sees_sup.mpr ?_⟩
  obtain ⟨hj,hd⟩ := World.sees_sup.mp hw
  obtain ⟨ha,hc⟩ := World.sees_sup.mp hj
  have hr := (triple_sees R hw.assigns).mp ha
  have hv := (World.sees_right.mp (hr.mono hb)).2
  refine ⟨hv,World.sees_tap.mpr ⟨hv.assigns,?_⟩⟩
  have he := (World.sees_tap.mp hc).2.add (World.sees_tap.mp (World.sees_left.mp hd).2).2
  exact he.congr (.of_forall fun i => funext fun s => by simp [change])

end
end Erdos137.Scalar.Frame.Cold.Prior
