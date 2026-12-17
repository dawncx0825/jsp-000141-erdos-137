import ScalarFrameAuxTaps

/- Applying the cost decoupling inequality to a fresh sum. Adapted from
OpenAI math d8a83e95, Calibration/SweepDither.lean (Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y Z X V : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Finite X] [AddCommGroup X] [AddCommGroup V]
  {A : Env Y} {I : Sector} {h d : ℝ}

def pad (U : Read L (fun _ => A)) (I : Sector) (d h : ℝ)
    (a : Y → V) (b : Z → V) : Read L (fun _ => A.prod (Env.atom I Z)) :=
  U.prod (Read.tap (up d) (fun _ => id)) ⊔ Read.tap (up h) (fun _ w => a w.1 + b w.2)

theorem recover_old (U : Read L (fun _ => A)) (I : Sector) (d h : ℝ)
    (a : Y → V) (b : Z → V) :
    (U ⊔ Read.tap (up h) (fun _ => a)).left (fun _ => Env.atom I Z) ≤
      pad U I d h a b ⊔ (Read.tap (up h) (fun _ => id)).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W z hz => World.sees_left.mpr ⟨hz.assigns,?_⟩
  rw [pad,World.sees_sup,World.sees_sup,World.sees_prod,World.sees_tap (a:=up h),
    World.sees_right,World.sees_tap (a:=up h)] at hz
  refine World.sees_sup.mpr ⟨hz.1.1.1,World.sees_tap.mpr ⟨hz.1.1.1.assigns,?_⟩⟩
  have he := hz.1.2.2.sub (hz.2.2.2.map (fun _ => b))
  simpa only [Pi.sub_def,id_eq,add_sub_cancel_right] using he

theorem extract (U : Read L (fun _ => A)) (a : Y → V) (b : Z → V)
    (Q : BProbe L I (fun _ => X)) (r : V → X) (z : Z → X)
    (ha : A.Typed I a) (hq : Q.Ceil h) (he : ∀ v w, r (v + b w) - r v = z w)
    (hold : ∀ W : World L, ∀ x, W.Sees U x → W.Has Q.raw (fun i w => r (a (x i w)))) :
    ((Read.tap (up d) (fun _ => id) ⊔ Q.read (fun _ => z)).right (fun _ => A)) ≤
      pad U I d h a b := by
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,?_⟩
  rw [pad,World.sees_sup,World.sees_prod,World.sees_tap (a:=up h)] at hx
  refine World.sees_sup.mpr ⟨hx.1.2,sees_read.mpr ⟨hx.1.2.assigns,?_⟩⟩
  have ht := (World.assigns_atom.mp hx.1.2.assigns).1.map (fun _ => b)
  have hu := hold W _ hx.1.1
  have ht' : W.Typed I (fun i w => r (a (x i w).1 + b (x i w).2)) := by
    exact ((hx.1.1.assigns.typed (.of_forall fun _ => ha)).add ht).map (fun _ => r)
  have hm : W.Has Q.raw (fun i w => r (a (x i w).1 + b (x i w).2)) :=
    World.Has.mono (World.has_tap.mpr ⟨ht',hx.2.2.map (fun _ => r)⟩) hq
  simpa only [Pi.sub_def,he] using hm.sub hu

theorem fresh_lower (U : Read L (fun _ => A)) (a : Y → V) (b : Z → V)
    (Q : BProbe L I (fun _ => X)) (r : V → X) (z : Z → X)
    (ha : A.Typed I a) (hq : Q.Ceil h) (he : ∀ v w, r (v + b w) - r v = z w)
    (hold : ∀ W : World L, ∀ x, W.Sees U x → W.Has Q.raw (fun i w => r (a (x i w))))
    {price : ℝ}
    (hp : (Read.tap (up d) (fun _ => id) : Read L (fun _ => Env.atom I Z)).cost +
      scale u I price ≤ (Read.tap (up d) (fun _ => id) ⊔ Q.read (fun _ => z)).cost) :
    (U ⊔ Read.tap (up h) (fun _ => a)).cost - U.cost + scale u I price ≤
      (pad U I d h a b).cost -
        (U.prod (Read.tap (up d) (fun _ => id) :
          Read L (fun _ => Env.atom I Z))).cost := by
  have hc := Read.cost_decouple (extract U a b Q r z ha hq he hold)
    (Read.tap (up h) (fun _ => id)) (recover_old U I d h a b)
  rw [Read.prod_cost,le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) ((add_le_add le_rfl hp).trans hc)
  abel

end
end Erdos137.Scalar.Frame.Cold
