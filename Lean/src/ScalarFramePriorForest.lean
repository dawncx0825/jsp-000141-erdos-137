import ScalarFramePriorUnshift
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {Z X : Type} [Finite X] [Nonempty X]
    {A : Env X}

structure Forest (L : ScaledModel v κ) (A : Env X) where
  I : Type
  [fi : Fintype I]
  Y : I → Type
  [finiteY : ∀ j, Finite (Y j)]
  [nonemptyY : ∀ j, Nonempty (Y j)]
  F : I → Type
  [field : ∀ j, Field (F j)]
  [finiteF : ∀ j, Finite (F j)]
  E : ∀ j, Env (Y j)
  size : I → ℕ
  b : I → ℝ
  e : I → ℝ
  S : I → Sector
  top : I → ℝ
  U : ∀ j, Read L.series (fun _ => E j)
  x : ∀ j, Y j → Fin (size j) → F j
  tree : ∀ j, RingTree L (F j) (U j) (x j) (S j) (top j) (b j) (e j)
  pair : X ≃ ∀ j, Y j
  iso : A.IsIso (Env.pi E) pair

attribute [instance] Forest.fi Forest.finiteY Forest.nonemptyY Forest.field Forest.finiteF

namespace Forest
variable (p : Forest L A)

def low := ∑ j : p.I, (p.b j + mass (p.S j) (p.size j) (p.F j) (p.top j) - p.e j)

def observations : Read L.series (fun _ => A) :=
  (Read.pi (fun j => p.U j ⊔ named (p.E j) (p.x j) (p.top j))).comap (fun _ => p.pair)

theorem bound (sat : Segre.Saturated L.series) :
    Asymptotic.const L.U p.low ≤ p.observations.cost := by
  rw [observations,Read.cost_comap (.of_forall fun _ => p.iso),Read.pi_cost,low,map_sum]
  exact Finset.sum_le_sum fun j _ => (p.tree j).enough sat
end Forest

end
end Erdos137.Scalar.Frame.Cold.Prior
