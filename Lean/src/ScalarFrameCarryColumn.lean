import ScalarFrameCarryTraceLeaf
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

/-- One place. The pure output and literal output can come from different auxiliary stages. -/
structure Column (X : Type) where
  R : Type
  F : Type
  [comm : CommRing R]
  [domain : IsDomain R]
  [field : Field F]
  s : Uniform R F
  g : Gradient
  C : Sector
  n : ℕ
  pos : 0 < n
  h : ℝ
  t : ℝ
  hot : g.base+h ≤ t
  spare : h + g.depth*g.slack ≤ g.bonus
  width : g.step*n = g.span
  raw : X → s.Trunc n
  clean : X → Fin n → F

attribute [instance] Column.comm Column.domain Column.field

namespace Column
variable (r : Column X)

def degree (j : Fin r.n) : ℝ := -(j.val:ℝ)/r.n
def actual (A : Env X) (j : Fin r.n) :=
  atom A (fun z => (r.s.slice j.isLt).proj (r.raw z)) r.g r.h (r.degree j)
def pure (A : Env X) (j : Fin r.n) :=
  atom A (fun z => r.clean z j) r.g r.h (r.degree j)

def Paired (p : Ramp L A) :=
  ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees (p.read r.g.span) z →
    ∃ (I : Type) (_ : Fintype I) (q : Terms I) (x : W.Val (fun _ => I → r.s.Trunc r.n)),
      Terms.Traces W r.g 0 q r.C x (r.s.cut r.n r.s.T) (r.s.base r.pos) r.t
        (fun i w => r.raw (z i w)) (fun i w => r.clean (z i w))

omit [Finite X] [Nonempty X] in
theorem tilt (j : Fin r.n) :
    r.g.base + r.h + r.g.span*r.degree j = r.g.base+r.h-r.g.step*j.val := by
  have hn : (r.n:ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  rw [degree,← r.width]
  field_simp
  ring

theorem read {p : Ramp L A} {z : W.Val (fun _ => X)} (hp : r.Paired p)
    (hs : W.Sees (p.read r.g.span) z) (j : Fin r.n)
    (hx : W.Sees ((r.actual A j).read L r.g.span) z) :
    W.Sees ((r.pure A j).read L r.g.span) z := by
  obtain ⟨I,_,q,x,h⟩ := hp W z hs
  simp only [actual,pure,atom,Gauge.read,World.sees_tap,r.tilt] at hx ⊢
  exact ⟨hx.1,r.s.trace_read r.pos h r.spare r.hot j hx.2⟩

variable (p : Ramp L A) (c : I → Column X)
def source := bundle p (fun i : Σ j, Fin (c j).n => (c i.1).actual A i.2)
def target := bundle p (fun i : Σ j, Fin (c j).n => (c i.1).pure A i.2)
theorem carry (hp : ∀ i, (c i).Paired p) (hs : ∀ i, (c i).g.span = t) :
    (target p c).read t ≤ (source p c).read t := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨h₀,h⟩ := (bundle_seen _ _).mp hz
  refine (bundle_seen _ _).mpr ⟨h₀,?_⟩
  rintro ⟨i,j⟩
  rw [← hs i] at h₀ h ⊢
  exact (c i).read (hp i) h₀ j (h ⟨i,j⟩)

end Column

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
