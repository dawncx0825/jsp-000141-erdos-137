import ScalarFrameCarryPlane
import ScalarFrameCarryJoin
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


variable [Finite R] {x y z : W.Val (fun _ => R)} {a : Angle}

theorem visible (hx : W.Typed a.left x) (hy : W.Typed a.right y)
    (hz : W.Typed a.mid z) (hx₀ : W.At 0 x) (hy₀ : W.At 0 y)
    (hw : W.Has (mask a.all a.mid h R) (fun i w => x i w*y i w - z i w))
    (ht : t ≤ h) (hh : t ≤ interpolate a b c)
    (hb : W.At (up b) x) (hc : W.At (up c) y) :
    W.At (up t) z := by
  obtain ⟨p,hl,hr,hm⟩ := plane a b c
  have h₁ : W.At p x := hb.cool_on hx (by simpa using hl)
  have h₂ : W.At p y := hc.cool_on hy (by simpa using hr)
  have h₃ : W.Has (mask a.all a.mid t R) (fun i w => x i w*y i w) :=
    gated (· * ·) a.left_le a.right_le a.mid_le hx hy hx₀ hy₀ h₁ h₂
      (fun s hs => hh.trans (hm s hs))
  have h₄ : W.Has (mask a.all a.mid t R) (fun i w => x i w*y i w - z i w) :=
    hw.mono (ProbeCalculus.Probe.mask_mono a.mid_le (by intro r _; simpa using ht))
  have h₅ : W.Has (mask a.all a.mid t R) z :=
    (h₃.sub h₄).congr (.of_forall fun i => funext fun w => by simp)
  have h₆ := (World.has_res a.mid_le).mpr ⟨hz,h₅⟩
  rw [mask,ProbeCalculus.Probe.res_mask _ _ a.mid_le] at h₆
  exact (World.has_tap.mp h₆).2

structure Sample (W : World L) (C : Sector) (x : W.Val (fun _ => I → R)) : Prop where
  typed : W.Typed C x
  floor : W.At 0 x

namespace Terms
variable (p : Terms I) (q : Terms J)
  {x : W.Val (fun _ => I → R)} {y : W.Val (fun _ => J → R)}
  {z : W.Val (fun _ => I × J → R)}

def Gate (W : World L) (a : Angle) (x : W.Val (fun _ => I → R))
    (y : W.Val (fun _ => J → R)) (z : W.Val (fun _ => I × J → R)) (h : ℝ) :=
  ∀ i j, W.Has (mask a.all a.mid h R)
    (fun r w => x r w i*y r w j - z r w (i,j))

omit [Fintype I] [Fintype J] in
theorem Gate.at_pair (g : Gate W a x y z h) (hx : Sample W a.left x) (hy : Sample W a.right y)
    (hz : Sample W a.mid z) (i : I) (j : J) (ht : t ≤ h)
    (hh : t ≤ interpolate a b c)
    (hb : W.At (up b) (fun r w => x r w i)) (hc : W.At (up c) (fun r w => y r w j)) :
    W.At (up t) (fun r w => z r w (i,j)) :=
  visible (hx.typed.map (fun _ m => m i)) (hy.typed.map (fun _ m => m j))
    (hz.typed.map (fun _ m => m (i,j))) (hx.floor.map (fun _ m => m i))
    (hy.floor.map (fun _ m => m j)) (g i j) ht hh hb hc
end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
