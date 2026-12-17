import ScalarFrameCarryActual
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool.Kit
open Erdos137.Up
variable {J : Type} [Fintype J] {Z : ℕ} {T : Finset (FinPlace K)} {v : FinPlace K}
  {d a b : ℕ} {C ε : ℝ} (r : Kit T v J Z n d C ε) (l : Leaves J Z)
  {Y Q X : Type} [Fintype Q] [Fintype Y] [Finite X] [Nonempty X] {A : Env X}
  {I' : Leaves J Z → Fin n → Sector} {B : Sector} {H : Q → ℝ} {e : ℝ}

variable (f : Factory K Y Q n e H portion I' 0 univ B)
  (x : Q → ∀ l : Leaves J Z, X → Symbols (d:=d) l v T n a b)
  (hx : ∀ q l j, A.Typed (I' l j) (fun w => x q l w))

def raw (q : Q) (j : Leaves J Z) : X → Vec K n := r.signal j a b ∘ (x q j)

include hx in
theorem raw_typed : ∀ q l i, A.Typed (I' l i) (fun u => r.raw x q l u i) :=
  fun q l i => (hx q l i).post (fun z => r.signal l a b z i)

variable [NeZero n]

def actual := Model.start r.matrix f r.ctx.δ
def fleet := (r.actual f).run (r.raw_typed x hx)

theorem descend {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (W : World L.series)
    (z : W.Val (fun _ => (r.fleet f x hx).work.Y))
    (hz : W.Sees (((r.fleet f x hx).work.aux.scale 1).read L) z) (q : Q) (i : Places T)
    (N : ℕ) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let _ := Local.finite (r.ctx.v i)
    (r.site i).Descent r.matrix W N
      (fun l j u => r.signal l a b (x q l ((r.fleet f x hx).work.proj (z j u))))
      (H q) (f.D q) (fun j u => (r.site i).extraction N ((r.fleet f x hx).out q (z j u))) := by
  let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
  let _ := Local.finite (r.ctx.v i)
  exact (r.site i).real_descent r.matrix f (r.raw_typed x hx) L W z hz q N

theorem error : (r.fleet f x hx).work.err ≤ (r.actual f).allowance (r.raw x) :=
  ((r.actual f).spec (r.raw_typed x hx)).2.2.1

end Pool.Kit

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Carry
#print axioms Pool.Kit.seed_actual
#print axioms Pool.Kit.binary_length
#print axioms Pool.Kit.unit_length
#print axioms Pool.Kit.upward_actual
#print axioms Pool.Kit.descend
#print axioms Pool.Kit.error
#check Pool.Kit.descend

