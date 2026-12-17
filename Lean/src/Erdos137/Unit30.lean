import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Monotone.Defs

namespace Erdos137

/-- Increasing enumeration of the positive integers coprime to 30. -/
def unit30 (i : ℕ) : ℕ :=
  30*(i/8) + (if i%8 = 0 then 1 else if i%8 = 1 then 7 else
    if i%8 = 2 then 11 else if i%8 = 3 then 13 else if i%8 = 4 then 17 else
    if i%8 = 5 then 19 else if i%8 = 6 then 23 else 29)

theorem unit30_lower (i : ℕ) : 30*(i/8) < unit30 i := by
  unfold unit30
  split_ifs <;> omega

private theorem unit30_rem (r : Fin 30) :
    Nat.gcd r.val 30 = 1 → ∃ j : Fin 8, unit30 j.val = r.val := by
  revert r
  decide +kernel

theorem unit30_surj (b : ℕ) (h : b.Coprime 30) : ∃ i, unit30 i = b := by
  have hg : Nat.gcd (b%30) 30 = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact h
  obtain ⟨⟨j,hj⟩,he⟩ := unit30_rem ⟨b%30,Nat.mod_lt _ (by decide)⟩ hg
  change unit30 j = b%30 at he
  refine ⟨8*(b/30)+j, ?_⟩
  unfold unit30 at he ⊢
  rw [show (8*(b/30)+j)/8 = b/30 by omega,
      show (8*(b/30)+j)%8 = j%8 by omega]
  rw [show j/8 = 0 by omega, Nat.mul_zero, Nat.zero_add] at he
  rw [he, Nat.add_comm, Nat.mod_add_div]

theorem unit30_mono : Monotone unit30 := by
  intro i j hij
  by_cases h : i/8 = j/8
  · have step : ∀ x y : Fin 8, x.val ≤ y.val → unit30 x.val ≤ unit30 y.val := by
      decide +kernel
    have hr : unit30 (i%8) ≤ unit30 (j%8) :=
      step ⟨i%8,Nat.mod_lt i (by decide)⟩ ⟨j%8,Nat.mod_lt j (by decide)⟩
        (show i%8 ≤ j%8 by omega)
    unfold unit30 at hr ⊢
    rw [Nat.mod_mod, Nat.mod_mod, show i%8/8 = 0 by omega,
      show j%8/8 = 0 by omega, Nat.mul_zero, Nat.zero_add, Nat.zero_add] at hr
    rw [h]
    exact Nat.add_le_add_left hr _
  · have hb : unit30 i < 30*(i/8+1) := by
      unfold unit30
      split_ifs <;> omega
    have := unit30_lower j
    omega

end Erdos137
