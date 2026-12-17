import ScalarMixed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/- Common dyadic shares and a mesh for all requests at fixed degree.
Unused places on the small side of the packet may be padded by zero. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {J : Type} [Fintype J]

theorem dyadic_cap (N : ℕ) (hn : 0 < N) :
    ∃ d Z : ℕ, 0 < d ∧ Z+1=2^d ∧ N ≤ Z ∧ Z < 2*N := by
  let d := Nat.log 2 N + 1
  have hl : N < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hu : 2^d ≤ 2*N := by
    rw [show d = Nat.log 2 N + 1 from rfl,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.pow_log_le_self _ hn.ne'
  exact ⟨d,2^d-1,Nat.zero_lt_succ _,by omega,by omega,by omega⟩

def smallLeaves (J : Type) [Fintype J] (Z : ℕ) :=
  2^Nat.clog 2 (Fintype.card J * (2*Z))

theorem leaf_space (Z : ℕ) (b : J → ℕ) (hb : ∀ j, b j ≤ 2*Z) :
    Nonempty ((Σ j : J, Fin (b j)) ↪ Fin (smallLeaves J Z)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sigma,Fintype.card_fin]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : J, 2*Z := sum_le_sum (fun j _ => hb j)
    _ = Fintype.card J * (2*Z) := by simp
    _ ≤ _ := Nat.le_pow_clog (by decide : 1 < 2) _

theorem shares (Z m : ℕ) (hm : 0 < m) :
    (Z:ℝ)*(1/(Z+1)) + m*(1/(((Z:ℝ)+1)*m)) = 1 := by
  field_simp

theorem mesh (Z k : ℕ) (hk : 0 < k) :
    ∃ w : ℕ, 2*Z ≤ k*w ∧ 0 < w ∧ (w:ℝ) ≤ 2*Z/k+1 := by
  refine ⟨2*Z/k+1,?_,Nat.zero_lt_succ _,?_⟩
  · rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mod_add_div (2*Z) k
    have hl := Nat.mod_lt (2*Z) hk
    omega
  · push_cast
    gcongr
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mpr
    exact_mod_cast Nat.div_mul_le_self (2*Z) k

end
end Erdos137.Scalar.Sink
