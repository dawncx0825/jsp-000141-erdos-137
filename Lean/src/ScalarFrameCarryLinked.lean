import ScalarFrameCarryPair
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {I J : Type} [Fintype I] [Fintype J]
  {t b c h : ℝ}



variable {G H M : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup M] [Finite M]
   {x x' : W.Val (fun _ => G)} {y y' : W.Val (fun _ => H)}
   {z z' : W.Val (fun _ => M)}

structure Linked (W : World L) (S : Sector) (t : ℝ) (x x' : W.Val (fun _ => G)) : Prop where
  typed : W.Typed S x
  typed' : W.Typed S x'
  at₀ : W.At 0 x
  at₀' : W.At 0 x'
  close : W.At (up t) (x-x')

theorem Linked.gate (a : Angle) (ht : 0 ≤ t)
    (hx : Linked W a.left (3*t) x x') (hy : Linked W a.right (3*t) y y')
    (hz : W.Typed a.mid z) (hz' : W.Typed a.mid z') (h₀ : W.At 0 z) (h₀' : W.At 0 z')
    (f : G → H → M) (hl : ∀ u v w, f (u-v) w = f u w - f v w)
    (hr : ∀ u v w, f u (v-w) = f u v - f u w)
    (h : W.Has (mask a.all a.mid t M) (fun i w => f (x i w) (y i w) - z i w))
    (h' : W.Has (mask a.all a.mid t M) (fun i w => f (x' i w) (y' i w) - z' i w)) :
    Linked W a.mid t z z' := by
  obtain ⟨p,hp,hq,hz₁⟩ := left_plane a ht
  obtain ⟨p',hp',hq',hz₂⟩ := right_plane a ht
  have dx := hx.typed.sub hx.typed'
  have dy := hy.typed.sub hy.typed'
  have h₁ := gated f a.left_le a.right_le a.mid_le dx hy.typed (hx.at₀.sub hx.at₀') hy.at₀
    (hx.close.cool_on dx (by simpa using hp)) (hy.at₀.cool_on hy.typed (by simpa using hq)) hz₁
  have h₂ := gated f a.left_le a.right_le a.mid_le hx.typed' dy hx.at₀' (hy.at₀.sub hy.at₀')
    (hx.at₀'.cool_on hx.typed' (by simpa using hp'))
    (hy.close.cool_on dy (by simpa using hq')) hz₂
  have h₃ : W.Has (mask a.all a.mid t M) (z-z') := by
    refine (((h₁.add h₂).sub h).add h').congr (.of_forall fun i => funext fun w => ?_)
    simp only [Pi.add_apply,Pi.sub_apply,hl,hr]
    abel
  have h₄ := (World.has_res a.mid_le).mpr ⟨hz.sub hz',h₃⟩
  rw [mask,ProbeCalculus.Probe.res_mask _ _ a.mid_le] at h₄
  exact ⟨hz,hz',h₀,h₀',(World.has_tap.mp h₄).2⟩

theorem Linked.move {S : Sector} (h : Linked W S b x x') (ht : t ≤ b)
    (hx : W.At (up t) x) : W.At (up t) x' :=
  (hx.sub (h.close.cool (by simpa using ht))).congr
    (.of_forall fun _ => funext fun _ => by simp)

theorem Linked.map {S : Sector} (h : Linked W S b x x') (f : G →+ H) :
    Linked W S b (fun i w => f (x i w)) (fun i w => f (x' i w)) :=
  ⟨h.typed.map (fun _ => f),h.typed'.map (fun _ => f),h.at₀.map (fun _ => f),
   h.at₀'.map (fun _ => f),(h.close.map (fun _ => f)).congr
    (.of_forall fun _ => funext fun _ => by simp)⟩


end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
