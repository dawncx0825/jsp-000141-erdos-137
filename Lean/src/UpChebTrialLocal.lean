import UpTensorJoinPhysical
import UpChebSweepMarked
import UpTensorLetterIso
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles]
    {P Q : History G σ → Packets K Λ G n b}
    {C : Menu K α β σ G n} {k : Λ → ℕ}
    {B H D top cap : ℝ}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

theorem local_extension [Fintype Λ] {p : Fin G} {x : State K σ G n}
    (W : WindowPrice.System K) {ξ : ℝ} {Δ : Λ → ℝ}
    (h : ∀ i, Nonempty (Grouping (P (x.basal p i).history) (Q (x.basal p i).history)))
    (u : Extension (child B H) State.step (C.rates k) (pay Q W) D p.val x ξ Δ) :
    Extension (child B H) State.step (C.rates k) (pay P W) D p.val x ξ Δ := by
  obtain ⟨y,z,e,hu⟩ := u
  refine ⟨y,z,e,?_⟩
  obtain ⟨q,hq,i,M,r,_,rfl,rfl⟩ := e
  have hp : q = p := Fin.ext hq
  subst q
  obtain ⟨g⟩ := h i
  have h₀ : pay P W (x.basal p i) = pay Q W (x.basal p i) := by
    funext l d
    exact g.cost _ W l d
  have h₁ : pay P W (x.install p i M r) = pay Q W (x.install p i M r) := by
    funext l d
    exact g.cost _ W l d
  rw [h₀,h₁]
  exact hu

variable {m : SweepScale C k B top cap} {a : History G σ}
open ProbeCalculus.BProbe
theorem Grouping.back (g : Grouping (P a) (Q a)) (l : Λ) {κ : ℝ}
    {L : ScaledModel m.v κ} (V : World L.series) {y}
    (hy : V.Sees (((Q a).T l).read L) y) :
    V.Sees (((P a).T l).read L) (fun i t => g.e.symm (y i t)) := by
  rw [g.prior,Test.read_pull]
  refine (World.sees_comap (.of_forall fun _ => g.iso.local)).mpr
    ⟨hy.assigns.map (.of_forall fun _ => g.iso.symm.local),?_⟩
  simpa [Function.comp_def] using hy

def RawPacket.regroup (r : RawPacket C k P m a) (g : Grouping (P a) (Q a))
    (hp : ∀ l, ((Q a).T l).Pure) : RawPacket C k Q m a where
  pure := hp
  mass := fun u => by rw [←g.cut,←g.mass]; exact r.mass u
  pos := g.mass ▸ r.pos
  X := r.X
  e := g.e.symm.trans r.e
  z := r.z
  value := by
    intro u j y
    have h := r.value u j (g.e.symm y)
    rw [g.coords,Equiv.apply_symm_apply] at h
    exact h
  small := r.small
  emits := by
    intro l κ hk L V y hy u t ht q hq d hd j hj
    have h := r.emits l κ hk L V _ (g.back (m:=m) l V hy) u t ht q hq d hd j hj
    simp only [g.cut,g.coords,Equiv.apply_symm_apply] at h
    exact h
  taps := by
    intro l κ hk L V y hy u j
    have h := r.taps l κ hk L V _ (g.back (m:=m) l V hy) u j
    simp only [g.cut,g.coords,Equiv.apply_symm_apply] at h
    exact h

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {Z : Env Y} {p : Fin G} {t : Fin (n+n)}
  (F : σ → Split K Λ A Z b p t) (s : σ)

def Split.neighbors (a : History G σ) : Packets K Λ G (n+n) b :=
  (F ((a p).getD s)).packets

theorem Split.neighbors_at (x : State K σ G (n+n)) (i : σ) :
    Split.neighbors F s (x.basal p i).history = (F i).packets := by
  simp [Split.neighbors,State.basal]

end
end Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge
#print axioms local_extension
#print axioms RawPacket.regroup
#print axioms Split.neighbors_at
