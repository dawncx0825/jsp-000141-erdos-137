import GeomTariffDilation

/- A routed trial over the same algebraic closure and on exactly the
   Gauss system used to define the scale-by-scale gap. -/
noncomputable section
namespace Erdos137.Relative.Joint.Common
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open WindowPrice Gauss NumberField Newton Cone Finset Hermite
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {κ : ℝ} (U : Common E)

structure Sheet (κ : ℝ) where
  X : Type
  [fx : Fintype X]
  [nx : Nonempty X]
  I : Type
  [fi : Fintype I]
  ι : I → Type
  [fj : ∀ i, Fintype (ι i)]
  R : Wired (AlgebraicClosure E) X ι
  H : Plane
  site : ∀ i, R.trial.site i = H
  b : ℕ
  pos : 0 < b
  C : ℝ
  ε : ℝ
  eps : 0 < ε
  w : ∀ i, ι i → ℝ
  d : ∀ v : InfinitePlace E, PlaceData U.S R w C ε (κ / b) (κ / ε) b v
  sector : I → Sector
  freq : ∀ i, ι i → ℝ
  positive : ∀ i j, 0 < freq i j

variable {U}
attribute [local instance] Sheet.fx Sheet.nx Sheet.fi Sheet.fj

def Sheet.probe (D : U.Sheet κ) : Probe E κ where
  A := AlgebraicClosure E
  alg := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  emb := algebraMap E (AlgebraicClosure E)
  S := U.S
  core := U.core
  X := D.X
  I := D.I
  ι := D.ι
  R := D.R
  H := D.H
  site := D.site
  copies := 1
  many := one_pos
  b := D.b
  pos := D.pos
  C := D.C
  ε := D.ε
  eps := D.eps
  w := D.w
  d := D.d
  sector := D.sector
  freq := D.freq
  positive := D.positive

variable (U) {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J]

def localGap (T : Test E A) (v : FinPlace E) (hk : 0 < κ) (q : Factor) :=
  (Pool.frozen U.Z U.P.v₀ q).testPrice.cost T - (Pool.thermal U.Z v hk q).cost T

def coldGap (T : Test E A) (κ : ℝ) (q : Factor) :=
  (Pool.frozen U.Z U.P.v₀ q).testPrice.cost (T.discount κ) -
    (Pool.frozen U.Z U.P.v₀ q).testPrice.cost T

theorem gap_sum (T : Test E A) (V : Finset (FinPlace E)) (hk : 0 < κ) (q : J → Factor) :
    (∑ j, (q j).val * Pool.gap U.Z U.P.v₀ T V hk (q j)) =
      (∑ v ∈ V, v.place.weight * (∑ j, (q j).val * U.localGap T v hk (q j))) -
      ∑ j, (q j).val * U.coldGap T κ (q j) := by
  simp only [Pool.gap,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,localGap,coldGap]
  rw [Finset.sum_comm (s := univ) (t := V),Finset.sum_comm (s := univ) (t := V)]
  simp only [mul_left_comm]

end Erdos137.Relative.Joint.Common
#print axioms Erdos137.Relative.Joint.Common.Sheet.probe
#print axioms Erdos137.Relative.Joint.Common.gap_sum
