import ScalarFramePriorRaw
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log sqrt)
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {F : Type} [Field F] [Finite F] {n : ℕ} {t : ℝ}

  {x : X → Fin n → F} {y : Y → Fin n → F} (a : Angle)

variable (P : Shadow.Stage K (A.prod B)) (z : P.Y → Fin (2*n) → F)
  (U : Read L.series (fun _ => A)) (V : Read L.series (fun _ => B))

def background :=
  (U.left (fun _ => B) ⊔ V.right (fun _ => A)).comap
    (B:=fun _ => P.env) (fun _ => P.proj) ⊔ P.aux.read L

def Fragment (L : ScaledModel v κ) (x : X → Fin n → F) (y : Y → Fin n → F) (t : ℝ) :=
  ∀ (W : World L.series) (w : W.Val (fun _ => P.Y)), W.Sees (P.aux.read L) w →
    W.Has (mask a.all a.mid t (Fin (2*n) → F)) (fun i s =>
      convolve (x (P.proj (w i s)).1) (y (P.proj (w i s)).2) - z (w i s))

theorem recovered_gate (hx : A.Typed a.left x) (hy : B.Typed a.right y)
    (hz : P.env.Typed a.mid z) (hg : Fragment a P z L x y t) :
    (jointGate U V a.all a.mid t convolve x y).comap (B:=fun _ => P.env)
      (fun _ => P.proj) ⊔ P.aux.read L ≤ background P U V ⊔ named P.env z t := by
  refine Read.le_iff.mpr fun W w hw => ?_
  obtain ⟨hb,ht⟩ := World.sees_sup.mp hw
  obtain ⟨hp,ha⟩ := World.sees_sup.mp hb
  have hd := (World.sees_comap (.of_forall fun _ => P.loc)).mp hp
  obtain ⟨hl,hr⟩ := World.sees_sup.mp hd.2
  refine World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => P.loc)).mpr
    ⟨hw.assigns,(jointGate_seen convolve a.left_le a.right_le hx hy U V hd.2.assigns).mpr
      ⟨⟨(World.sees_left.mp hl).2,(World.sees_right.mp hr).2⟩,?_⟩⟩,ha⟩
  have hm := mask_of_site (t:=t) a.mid_le
    (hw.assigns.typed (.of_forall fun _ => hz.mono a.mid_le))
    (hw.assigns.zero.map (fun _ => z)) (World.sees_tap.mp ht).2 (by simp)
  exact ((hg W w ha).add hm).congr (.of_forall fun i => funext fun s => by simp)

theorem inherited (sat : Segre.Saturated L.series) (ht : 0 ≤ t)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y)
    (hz : P.env.Typed a.mid z) (hg : Fragment a P z L x y t)
    {b c e d : ℝ} (hl : Adequate U x a.left (3*t) b e) (hr : Adequate V y a.right (3*t) c d) :
    Adequate (background P U V) z a.mid t (b+c+P.base) (e+d+fall a n F t) := by
  have h := raw_gate a sat ht hx hy hl hr
  have hu := (P.balance L zero_le_one (jointGate U V a.all a.mid t convolve x y)).1
  rw [one_mul,Test.scale_one] at hu
  refine le_trans ?_ (hu.trans (Read.cost_mono (recovered_gate a P z U V hx hy hz hg)))
  rw [show b+c+P.base+mass a.mid (2*n) F t-(e+d+fall a n F t) =
    b+c+mass a.mid (2*n) F t-(e+d+fall a n F t)+P.base by ring,map_add]
  exact add_le_add h le_rfl

end
end Erdos137.Scalar.Frame.Cold.Prior
