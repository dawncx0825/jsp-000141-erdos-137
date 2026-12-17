import ScalarFrameCarrySeed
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


variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

def bundle (p : Ramp L A) (g : I → Gauge A) : Ramp L A where
  fixed := p.fixed
  n := Fintype.card (Fin p.n ⊕ I)
  terms := Sum.elim p.terms g ∘ (Fintype.equivFin (Fin p.n ⊕ I)).symm

theorem bundle_seen (p : Ramp L A) (g : I → Gauge A) {x : W.Val (fun _ => X)} :
    W.Sees ((bundle p g).read t) x ↔
      W.Sees (p.read t) x ∧ ∀ i, W.Sees ((g i).read L t) x := by
  simp only [bundle,Ramp.read,World.sees_sup,World.sees_finset_sup,mem_univ,
    forall_true_left,Function.comp_apply]
  rw [Equiv.forall_congr_left (Fintype.equivFin (Fin p.n ⊕ I)).symm]
  simp [Sum.forall,and_assoc]
  intro _ _
  exact ⟨fun h => ⟨fun i => h.1 i (mem_univ _),fun i => h.2 i (mem_univ _)⟩,
    fun h => ⟨fun i _ => h.1 i,fun i _ => h.2 i⟩⟩

def atom (A : Env X) {Y : Type} (x : X → Y) (g : Gradient) (h z : ℝ) : Gauge A :=
  ⟨Y,x,g.base+h,z⟩

structure Ticket (X : Type) where
  R : Type
  F : Type
  [comm : CommRing R]
  [field : Field F]
  I : Type
  [fi : Fintype I]
  B : Sector
  j : ℕ
  s : Slice R F j
  g : Gradient
  h : ℝ
  slope : ℝ
  p : Terms I
  x : X → I → R

attribute [instance] Ticket.comm Ticket.field Ticket.fi

namespace Ticket
variable (r : Ticket X)
def actual (A : Env X) := atom A (fun z => r.s.proj (r.p.total r.s.T (r.x z))) r.g r.h r.slope
def clean (A : Env X) := atom A (fun z => r.p.coeff r.j (r.s.residue ∘ r.x z)) r.g r.h r.slope

structure Good (p : Ramp L A) (t : ℝ) : Prop where
  slope : t*r.slope = -(r.g.step*r.j)
  spare : r.h + r.g.depth*r.g.slack ≤ r.g.bonus
  ready : ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees (p.read t) z →
    Terms.Ready W r.g 0 r.p r.B (fun i w => r.x (z i w))

theorem transfer {p : Ramp L A} {z : W.Val (fun _ => X)}
    (hr : r.Good p t) (h₀ : W.Sees (p.read t) z) (hs : W.Sees ((r.actual A).read L t) z) :
    W.Sees ((r.clean A).read L t) z := by
  simp only [actual,clean,atom,Gauge.read,World.sees_tap,hr.slope,← sub_eq_add_neg] at hs ⊢
  exact ⟨hs.1,(hr.ready W z h₀).digit r.s hr.spare hs.2⟩

end Ticket

theorem jointly (p : Ramp L A) (r : I → Ticket X) (hr : ∀ i, (r i).Good p t) :
    (bundle p (fun i => (r i).clean A)).read t ≤
      (bundle p (fun i => (r i).actual A)).read t := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨h₀,h⟩ := (bundle_seen _ _).mp hz
  exact (bundle_seen _ _).mpr ⟨h₀,fun i => (r i).transfer (hr i) h₀ (h i)⟩

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
