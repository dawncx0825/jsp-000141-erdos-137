import ScalarFramePriorForest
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

structure ScheduleCost (W : Read L.series (fun _ => A)) (shift : ℝ) where
  I : Type
  [fi : Fintype I]
  Y : I → Type
  [finiteY : ∀ j, Finite (Y j)]
  [nonemptyY : ∀ j, Nonempty (Y j)]
  S : I → Sector
  equiv : X ≃ ∀ i, Y i
  iso : A.IsIso (Env.pi fun i => Env.atom (S i) (Y i)) equiv
  t : I → ℝ
  nonneg : ∀ i, 0 ≤ t i
  extra : ℝ
  pay : W.UB ((Read.pi fun i =>
    (Read.tap (up (t i)) (fun _ => id) : Read L.series (fun _ => Env.atom (S i) (Y i)))).comap
      (fun _ => equiv)) (Asymptotic.const L.U extra)

attribute [instance] ScheduleCost.fi ScheduleCost.finiteY ScheduleCost.nonemptyY

namespace ScheduleCost
variable {W : Read L.series (fun _ => A)} {shift : ℝ} (P : ScheduleCost W shift)

def total := (∑ i, (P.S i).mass * (P.t i - shift) * log (Nat.card (P.Y i))) + P.extra

theorem base (h : 0 ≤ shift) :
    (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)).cost =
      Asymptotic.const L.U (∑ i, (P.S i).mass * shift * log (Nat.card (P.Y i))) := by
  let E := Env.pi (fun i => Env.atom (P.S i) (P.Y i))
  have he : (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)) =
      (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => E)).comap (fun _ => P.equiv) := by
    rw [Read.comap_tap (.of_forall fun _ => P.iso.local)]
    refine Read.ext fun W z hz => ?_
    simp only [World.sees_tap,hz,true_and,id_eq]
    exact ⟨fun ha => ha.map (fun _ => P.equiv),
      fun ha => ha.of_factors (.of_forall fun _ _ _ h => P.equiv.injective h)⟩
  rw [he,Read.cost_comap (.of_forall fun _ => P.iso)]
  simp only [E,Read.cost_tap_id_pi,Read.cost_tap_id_atom_up h,map_sum]

theorem ceiling (hs : 0 ≤ shift) {a : ℝ} (ha : P.total ≤ a) :
    W.cost ≤ (Read.tap (up shift) (fun _ => id) : Read L.series (fun _ => A)).cost +
      Asymptotic.const L.U a := by
  refine P.pay.cost.trans ?_
  rw [Read.cost_comap (.of_forall fun _ => P.iso),Read.pi_cost,P.base hs]
  simp only [Read.cost_tap_id_atom_up (P.nonneg _),← map_sum,← map_add,Asymptotic.const_le]
  refine le_trans ?_ (add_le_add (le_refl _) ha)
  rw [total,← add_assoc,← Finset.sum_add_distrib]
  exact (congrArg (· + P.extra) (Finset.sum_congr rfl fun i _ => by ring)).le
end ScheduleCost

end
end Erdos137.Scalar.Frame.Cold.Prior
