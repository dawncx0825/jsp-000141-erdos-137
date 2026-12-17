import UpTensorLetterEnds
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
variable {X : Type*} (f : Fin G → σ → X → X) (x : X)

def run (a : History G σ) : ℕ → X
  | 0 => x
  | i+1 => if h : i < G then match a ⟨i,h⟩ with
      | none => run a i
      | some s => f ⟨i,h⟩ s (run a i)
    else run a i

theorem run_empty (i : ℕ) : run f x (fun _ => none) i = x := by
  induction i with
  | zero => rfl
  | succ i ih => simp [run,ih]

theorem run_stable {a : History G σ} {i : ℕ} (ha : Filled i a) (j : ℕ) (hj : i ≤ j) :
    run f x a j = run f x a i := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [run]
    split
    · rename_i h
      rw [(ha ⟨j,h⟩).mpr hj]
      exact ih
    exact ih

theorem run_earlier (a : History G σ) (p : Fin G) (z : σ) (j : ℕ) (hj : j ≤ p.val) :
    run f x (Function.update a p (some z)) j = run f x a j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < G := by omega
    have he : (⟨j,h⟩ : Fin G) ≠ p := fun eq => by
      have := congrArg Fin.val eq; simp only at this; omega
    rw [run,run,dite_eq_left h,dite_eq_left h,Function.update_of_ne he,ih (by omega)]

theorem run_step (a : History G σ) (p : Fin G) (z : σ) (ha : Filled p.val a) :
    run f x (Function.update a p (some z)) G = f p z (run f x a G) := by
  have hu : Filled (p.val+1) (Function.update a p (some z)) := by
    intro q
    by_cases e : q = p
    · subst q; simp
    have hn : q.val ≠ p.val := fun h => e (Fin.ext h)
    rw [Function.update_of_ne e,ha];omega
  rw [run_stable f x hu G p.isLt,run_stable f x ha G p.isLt.le,run,dite_eq_left p.isLt,
    Fin.eta,Function.update_self,run_earlier f x a p z _ le_rfl]
end
end Erdos137.Calibration.Edge.Joint
#print axioms Erdos137.Calibration.Edge.Joint.run_step
