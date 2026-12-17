import ScalarFramePriorChannel
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}
  {F : Type} [Finite F] [AddCommGroup F] {I : Sector} {t : ℝ}

variable {G H : Type} [Finite G] [AddCommGroup G] [Finite H] [AddCommGroup H]
  {W : World L} {J K : Sector} {x : X → F} {y : Y → G} {z : Z → G}
  {h : ℝ}

variable {M : Sector} (f : F → G → H)

def jointGate (U : Read L (fun _ => A)) (V : Read L (fun _ => B)) (K M : Sector)
    (t : ℝ) (f : F → G → H) (x : X → F) (y : Y → G) :=
  U.left (fun _ => B) ⊔ V.right (fun _ => A) ⊔ channel A B K M t f x y

omit [Finite F] [AddCommGroup F] [Finite G] [AddCommGroup G] in
theorem jointGate_seen (hi : I ≤ K) (hj : J ≤ K)
    (hx : A.Typed I x) (hy : B.Typed J y) (U : Read L (fun _ => A)) (V : Read L (fun _ => B))
    {w : W.Val (fun _ => X × Y)} (hw : W.Assigns (fun _ => A.prod B) w) :
    W.Sees (jointGate U V K M t f x y) w ↔
    (W.Sees U (fun i s => (w i s).1) ∧ W.Sees V (fun i s => (w i s).2)) ∧
      W.Has (mask K M t H) (fun i s => f (x (w i s).1) (y (w i s).2)) := by
  simp only [jointGate,World.sees_sup,World.sees_left,World.sees_right,
    channel_seen f hi hj hx hy,hw,true_and]

set_option maxHeartbeats 420000 in
omit [Finite F] [AddCommGroup F] in
theorem replace (hi : I ≤ K) (hj : J ≤ K) (hm : M ≤ K)
    (hx : A.Typed I x) (hy : B.Typed J y) (hz : C.Typed J z)
    (hf : ∀ x y z, f x (y-z) = f x y - f x z)
    (hp : ∃ p : Plane, (∀ r ∈ I, temp r p ≤ 0) ∧ (∀ r ∈ J, temp r p ≤ h) ∧
      (∀ r ∈ M, t ≤ temp r p)) (hh : 0 ≤ h)
    (U : Read L (fun _ => A)) (V : Read L (fun _ => B)) :
    (jointGate U (⊥ : Read L (fun _ => C)) K M t f x z).cost +
      (V ⊔ named B y h).cost ≤ (jointGate U V K M t f x y).cost +
        Asymptotic.const u (J.mass*h*log (Nat.card G)) := by
  obtain ⟨p,hl,hr,hp⟩ := hp
  refine backlink hy hz hh _ _ V (le_sup_right.trans le_sup_left) ?_
  intro W w hw hs hd
  let a := fun i s => x (w i s).1.1
  let b := fun i s => y (w i s).2 - z (w i s).1.2
  have hA : W.Assigns (fun _ => A.prod B) (fun i s => ((w i s).1.1,(w i s).2)) := hs.assigns
  have hC := hw.map (.of_forall fun _ => Env.local_fst)
  obtain ⟨⟨hU,hV⟩,hmul⟩ := (jointGate_seen f hi hj hx hy U V hA).mp hs
  refine (jointGate_seen f hi hj hx hz U ⊥ hC).mpr ⟨⟨hU,?_⟩,?_⟩
  · exact World.sees_bot.mpr (hC.map (.of_forall fun _ => Env.local_snd))
  have hx' : W.Typed I a := hw.typed (.of_forall fun _ => (hx.comp Env.local_fst).comp Env.local_fst)
  have hb : W.Typed J b :=
    (hw.typed (.of_forall fun _ => hy.comp Env.local_snd)).sub
      (hw.typed (.of_forall fun _ => (hz.comp Env.local_snd).comp Env.local_fst))
  have ha : W.At 0 a := hw.zero.map (fun _ t => x t.1.1)
  have hb' : W.At 0 b := hw.zero.map (fun _ t => y t.2 - z t.1.2)
  have hg := gated (t:=t) f hi hj hm hx' hb ha hb' (ha.cool_on hx' (by simpa using hl))
    (hd.cool_on hb (by simpa using hr)) hp
  exact (hmul.sub hg).congr (.of_forall fun i => funext fun s => by simp [a,b,hf])

end
end Erdos137.Scalar.Frame.Cold.Prior
