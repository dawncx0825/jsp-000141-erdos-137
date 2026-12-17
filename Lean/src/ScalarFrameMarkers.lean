import ScalarFrameTreeSupply
import UpSignals
import OAI.NumberTheory.Beal.WindowPrice.Sees

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {A : Env X} {W : World L.series} {x : W.Val (fun _ => X)}
  {a H : ℝ} {p : Padding}

def PaddedRead (L : ScaledModel v κ) (W : World L.series)
    (I : Sector) (p : Padding) (B : Band) (g : Gal(K/ℚ)) (t : ℝ)
    (u : W.Val (fun _ => 𝓞 K)) :=
  ∀ D : Band, D = p.left B ∨ D = B ∨ D = p.right B →
    L.RealizesProfile W (.full I) (D.up 0 t) (g • u)

theorem marker_one (I : Sector) (f : X → 𝓞 K) (hf : A.Typed I f)
    (B : Band) (g : Gal(K/ℚ))
    (hx : W.Sees (((Test.win (Win.marker I _ (hf.post (act g))) B H).scale a).read L) x) :
    L.RealizesProfile W (.full I) (B.up 0 (a*H)) (g • (fun i w => f (x i w))) := by
  rw [Test.win,Test.scale_run,Test.read_run] at hx
  simp only [Cmd.read,Win.slope_one (w:=Win.marker _ _ _) rfl,Win.sees_read,Band.lid_zero] at hx
  exact hx.2

theorem batch_read (B : Batch K A) (i : Fin B.d) (j : Fin B.J.N)
    (hx : W.Sees (((edgeTest B p + B.test).scale a).read L) x) :
    PaddedRead L W (B.I i) p (B.J.band j) (B.J.label j) (a*B.top i j)
      (fun l w => B.signal i (x l w)) := by
  rw [map_add,Test.read_add,World.sees_sup] at hx
  obtain ⟨hl,hm⟩ := hx
  simp only [edgeTest,Batch.test,map_sum,Test.read_sum,World.sees_finset_sup,mem_univ,
    forall_true_left] at hl hm
  have he := (hl.2 i).2 j
  rw [Padding.extra,map_add,Test.read_add,World.sees_sup] at he
  rintro D (rfl|rfl|rfl)
  · exact marker_one _ _ (B.typed i) _ _ he.1
  · exact marker_one _ _ (B.typed i) _ _ ((hm.2 i).2 j)
  exact marker_one _ _ (B.typed i) _ _ he.2

theorem catalog_read {I : Type} [Fintype I] (P : I → Prop)
    (G : {i // P i} → Batch K A) (rest : Test K A) (l : {i // P i})
    (hx : W.Sees (((catalog P G p rest).test.scale a).read L) x) :
    W.Sees (((edgeTest (G l) p + (G l).test).scale a).read L) x := by
  rw [show_catalog,map_add,Test.read_add,World.sees_sup,map_sum,Test.read_sum] at hx
  exact (World.sees_finset_sup.mp hx.2).2 l (mem_univ _)

end
end Erdos137.Scalar.Frame.Cold
