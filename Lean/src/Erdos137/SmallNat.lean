import Mathlib.Data.Nat.Factorial.BigOperators

namespace Erdos137.Beal
open Finset

def pointOK (m i u v : ℕ) : Prop :=
  40000 ≤ u ∧ u ≤ 500000 ∧
  ((u ≤ 120000 ∧ v+40000 ≤ u ∧ (m^2+4*(m-2*i+(2*i-m))^2)*u^2 ≤ m*1000000^2) ∨
   (120000 ≤ u ∧ v+160000 ≤ 2*u ∧ 625*(m^2+4*(m-2*i+(2*i-m))^2)*u^4 ≤ 9*m*1000000^4))

instance (m i u v : ℕ) : Decidable (pointOK m i u v) := by
  unfold pointOK
  infer_instance

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

end Erdos137.Beal
