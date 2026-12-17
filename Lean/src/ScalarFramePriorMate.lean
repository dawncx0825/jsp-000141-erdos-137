import ScalarFramePriorSite

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}


abbrev Data (W : World L) (K : Type) [Field K] (n : ℕ) := W.Val (fun _ => Vec K n)

variable {n : ℕ} {J : Sector} {α β : 𝓞 K}

structure Mate (W : World L) (J : Sector) (t : ℝ) (α : 𝓞 K)
    (x y : W.Val (fun _ => 𝓞 K)) : Prop where
  xt : W.Typed J x
  yt : W.Typed J y
  x0 : W.At 0 x
  y0 : W.At 0 y
  diff : W.At (up t) (fun i w => y i w - α*x i w)

def Matched (W : World L) (J : Sector) (t : ℝ) (α : 𝓞 K) (x y : Data W K n) :=
  ∀ j, Mate W J t α (fun i w => x i w j) (fun i w => y i w j)

omit [NumberField K] in
theorem weighted {x y : Data W K n} (hx : Matched W J t α x y) (p : Vec K n) :
    Mate W J t α (fun i w => lin p (x i w)) (fun i w => lin p (y i w)) := by
  have xt : W.Typed J x := World.typed_pi.mpr fun j => (hx j).xt
  have yt : W.Typed J y := World.typed_pi.mpr fun j => (hx j).yt
  have x0 : W.At 0 x := World.at_pi.mpr fun j => (hx j).x0
  have y0 : W.At 0 y := World.at_pi.mpr fun j => (hx j).y0
  have hd : W.At (up t) (fun i w j => y i w j - α*x i w j) :=
    World.at_pi.mpr fun j => (hx j).diff
  refine ⟨xt.map (fun _ => lin p),yt.map (fun _ => lin p),
    x0.map (fun _ => lin p),y0.map (fun _ => lin p),?_⟩
  refine (hd.map (fun _ => lin p)).congr (.of_forall fun i => funext fun w => ?_)
  simp only [lin,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl (fun j _ => by ring))

omit [NumberField K] in
theorem mate_mul (a : Angle) (ht : 0 ≤ t)
    {x y z w : W.Val (fun _ => 𝓞 K)}
    (hx : Mate W a.left (3*t) α x y) (hz : Mate W a.right (3*t) β z w) :
    W.HasTapMod (output a) t 0
      (fun i u => y i u * w i u - (α*β)*(x i u * z i u)) := by
  let dx := fun i u => y i u - α*x i u
  let dz := fun i u => w i u - β*z i u
  let v := fun i u => α*x i u
  have vt : W.Typed a.left v := hx.xt.map (fun _ r => α*r)
  have v0 : W.At 0 v := hx.x0.map (fun _ r => α*r)
  have dt : W.Typed a.left dx := hx.yt.sub vt
  have d0 : W.At 0 dx := hx.y0.sub v0
  have st : W.Typed a.right dz := hz.yt.sub (hz.xt.map (fun _ r => β*r))
  have s0 : W.At 0 dz := hz.y0.sub (hz.x0.map (fun _ r => β*r))
  obtain ⟨p,hl,hr,hm⟩ := left_plane a ht
  have h1 := product_mask a dt hz.yt d0 hz.y0 hl hr hm hx.diff
  obtain ⟨q,hq,hq',hs⟩ := right_plane a ht
  have h2 : W.HasTapMod (output a) t 0 (v*dz) :=
    World.hasTapMod_of_at ((vt.mono a.left_le).mul (st.mono a.right_le)) (v0.mul s0)
      ((v0.cool_on vt (by simpa using hq)).mul (hz.diff.cool_on st (by simpa using hq'))) hs
  refine (h1.add h2).congr (.of_forall fun i => funext fun u => ?_)
  simp only [Pi.add_apply,Pi.mul_apply,v,dx,dz]
  ring

end
end Erdos137.Scalar.Frame.Cold.Prior
