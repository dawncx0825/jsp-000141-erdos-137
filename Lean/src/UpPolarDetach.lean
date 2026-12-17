import UpPolarInterp
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  {t d e m : ℝ}

def Detached (M : Read L (fun _ => A.prod B)) (N : Read L (fun _ => B)) :=
  ∃ D : Read L (fun _ => A), N.right (fun _ => A) ≤ M ⊔ D.left (fun _ => B)

theorem detach_read {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {I : Sector} (P : Probe L I Z) (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i)
    (hf : ∀ᶠ i in u, A.Typed I (f i)) (hg : ∀ᶠ i in u, B.Typed I (g i)) :
    Detached (A:=A) (B:=B) (P.read (fun i w => f i w.1 + g i w.2)) (P.read g) := by
  have hh : ∀ᶠ i in u, (A.prod B).Typed I (fun w => f i w.1 + g i w.2) := by
    filter_upwards [hf,hg] with i hi hj
    exact fun _ _ h => congrArg₂ (·+·) (hi h.1) (hj h.2)
  refine ⟨P.read f,Read.le_iff.mpr fun W w hw => World.sees_right.mpr ⟨hw.assigns,?_⟩⟩
  obtain ⟨h,h'⟩ := World.sees_sup.mp hw
  have a := (World.sees_read hh |>.mp h).2
  have b := (World.sees_read hf |>.mp (World.sees_left.mp h').2).2
  refine (World.sees_read hg).mpr ⟨hw.assigns.map (.of_forall fun _ => Env.local_snd),?_⟩
  exact (a.sub b).congr (.of_forall fun i => funext fun z => by simp)

theorem detached_sup {α : Type} (S : Finset α)
    {M : α → Read L (fun _ => A.prod B)} {N : α → Read L (fun _ => B)}
    (h : ∀ i, Detached (M i) (N i)) :
    Detached (S.sup M) (S.sup N) := by
  choose D hD using h
  refine ⟨S.sup D,Read.le_iff.mpr fun W w hw => World.sees_right.mpr ⟨hw.assigns,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hw
  have hv := (World.sees_left.mp h₂).2
  refine World.sees_finset_sup.mpr ⟨hw.assigns.map (.of_forall fun _ => Env.local_snd),fun i hi => ?_⟩
  have hj := World.sees_sup.mpr ⟨h₁.mono (le_sup (f:=M) hi),
    World.sees_left.mpr ⟨hw.assigns,hv.mono (le_sup (f:=D) hi)⟩⟩
  exact (World.sees_right.mp (hj.mono (hD i))).2

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.detach_read
#print axioms Erdos137.Calibration.detached_sup
