import ScalarFramePriorBacklink
import ScalarFramePriorSite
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
  {W : World L} {J K : Sector} {x : W.Val (fun _ => F)} {y : W.Val (fun _ => G)}
  {h : ℝ}

def mask (I J : Sector) (t : ℝ) (F : Type) [Finite F] [AddCommGroup F] :
    ProbeCalculus.Probe L I (fun _ => F) := ProbeCalculus.Probe.mask J 0 (up t)

theorem mask_of_site (hJ : J ≤ I) (hx : W.Typed I x)
    (h₀ : W.At 0 x) {p : Plane} (ha : W.At p x) (hr : ∀ r ∈ J, t ≤ temp r p) :
    W.Has (mask I J t F) x := by
  refine (World.has_sup.mpr ⟨World.has_tap.mpr ⟨hx,h₀⟩,World.has_tap.mpr ⟨hx,ha⟩⟩).mono ?_
  rw [mask,ProbeCalculus.Probe.mask,ProbeCalculus.Probe.focus_le_iff hJ le_sup_left,ProbeCalculus.Probe.res_sup _ _ hJ,
    ProbeCalculus.Probe.res_tap p hJ]
  exact le_sup_of_le_right (ProbeCalculus.Probe.tap_mono (by simpa))

omit [Finite F] [AddCommGroup F] [Finite G] [AddCommGroup G] in
theorem gated (f : F → G → H) (hi : I ≤ K) (hj : J ≤ K)
    {M : Sector} (hm : M ≤ K) {p : Plane}
    (hx : W.Typed I x) (hy : W.Typed J y) (xt : W.At 0 x) (yt : W.At 0 y)
    (xp : W.At p x) (yp : W.At p y) (hr : ∀ r ∈ M, t ≤ temp r p) :
    W.Has (mask K M t H) (fun i w => f (x i w) (y i w)) :=
  mask_of_site hm (((hx.mono hi).pair (hy.mono hj)).map (fun _ z => f z.1 z.2))
    ((xt.pair yt).map (fun _ z => f z.1 z.2)) ((xp.pair yp).map (fun _ z => f z.1 z.2)) hr

section
variable {x : X → F} {y : Y → G} {z : Z → G}
def channel (A : Env X) (B : Env Y) (K M : Sector) (t : ℝ)
    (f : F → G → H) (x : X → F) (y : Y → G) : Read L (fun _ => A.prod B) :=
  (mask K M t H).read (fun _ r => f (x r.1) (y r.2))

omit [Finite F] [AddCommGroup F] [Finite G] [AddCommGroup G] in
theorem channel_seen (f : F → G → H) (hi : I ≤ K) (hj : J ≤ K)
    (hx : A.Typed I x) (hy : B.Typed J y) {M : Sector} {w : W.Val (fun _ => X × Y)} :
    W.Sees (channel A B K M t f x y) w ↔ W.Assigns (fun _ => A.prod B) w ∧
      W.Has (mask K M t H) (fun i v => f (x (w i v).1) (y (w i v).2)) := by
  have he : (A.prod B).Typed K (fun r => f (x r.1) (y r.2)) :=
    fun _ _ h => congrArg₂ f ((hx.mono hi) h.1) ((hy.mono hj) h.2)
  exact World.sees_read (.of_forall fun _ => he)

end
end
end Erdos137.Scalar.Frame.Cold.Prior
