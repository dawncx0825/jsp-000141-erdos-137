import ScalarFramePriorReplace
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log)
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

omit [Finite F] [AddCommGroup F] [Finite G] [AddCommGroup G] in
theorem permute (hi : I ≤ K) (hj : J ≤ K)
    (hx : A.Typed I x) (hy : B.Typed J y) (U : Read L (fun _ => A)) (V : Read L (fun _ => B)) :
    (jointGate U V K M t f x y).cost =
    (jointGate V U K M t (fun a b => f b a) y x).cost := by
  have hs : (A.prod B).IsIso (B.prod A) (Equiv.prodComm _ _) :=
    fun _ _ _ => and_comm
  rw [← Read.cost_comap (.of_forall fun _ => hs)]
  refine congrArg Read.cost (Read.ext fun W w hw => ?_)
  rw [World.sees_comap (.of_forall fun _ => hs.local),and_iff_right hw,
    jointGate_seen f hi hj hx hy U V hw,
    jointGate_seen _ hj hi hy hx V U (hw.map (.of_forall fun _ => hs.local))]
  exact and_congr and_comm Iff.rfl

def fresh (L : Series u) (a : Angle) (t : ℝ) (f : F → G → H) :=
  jointGate (⊥ : Read L (fun _ => Env.atom a.left F)) (⊥ : Read L (fun _ => Env.atom a.right G))
    a.all a.mid t f id id

theorem both (a : Angle) (ht : 0 ≤ t)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y)
    (hf : ∀ x y z, f x (y-z) = f x y - f x z)
    (hg : ∀ x y z, f (x-y) z = f x z - f y z)
    (U : Read L (fun _ => A)) (V : Read L (fun _ => B)) :
    (fresh L a t f).cost + (U ⊔ named A x (3*t)).cost + (V ⊔ named B y (3*t)).cost ≤
      (jointGate U V a.all a.mid t f x y).cost +
      Asymptotic.const u (a.ω * (3*t) * log (Nat.card F)) +
      Asymptotic.const u (a.ω * (3*t) * log (Nat.card G)) := by
  have hF : (Env.atom a.left F).Typed a.left id := Env.typed_atom
  have hG : (Env.atom a.right G).Typed a.right id := Env.typed_atom
  have hr := replace f a.left_le a.right_le a.mid_le hx hy hG hf
    (right_plane a ht) (by positivity) U V
  have hl := replace (fun c d => f d c) a.right_le a.left_le a.mid_le hG hx hF
    (fun c d e => hg d e c) (h:=3*t) (t:=t) (by
      obtain ⟨p,h₁,h₂,h₃⟩ := left_plane a ht
      exact ⟨p,h₂,h₁,h₃⟩) (by positivity : 0 ≤ 3*t) ⊥ U
  rw [← permute (M:=a.mid) f a.left_le a.right_le hF hG,
    ← permute (M:=a.mid) f a.left_le a.right_le hx hG,a.mass_left] at hl
  rw [a.mass_right] at hr
  unfold fresh
  refine (add_le_add_left hl _).trans ?_
  rw [add_right_comm _ _ ((V ⊔ _).cost),add_right_comm _ _ (Asymptotic.const u (a.ω * (3*t) * log (Nat.card G)))]
  exact add_le_add_left hr _

end
end Erdos137.Scalar.Frame.Cold.Prior
