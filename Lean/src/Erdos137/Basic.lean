import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Associated

namespace Erdos137

/-- The block starting at a, of length k. -/
def block (a k : ℕ) := ∏ i ∈ Finset.range k, (a + i)

def HasSimple (v : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ ¬ p ^ 2 ∣ v

def Powerful (v : ℕ) : Prop := ∀ p ∈ v.primeFactors, p ^ 2 ∣ v

theorem simple_iff (v : ℕ) : HasSimple v ↔ ¬ Powerful v := by
  constructor
  · rintro ⟨p,hp,hd,hs⟩ h
    have hv : v ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
    exact hs (h p (hp.mem_primeFactors hd hv))
  · intro h
    unfold Powerful at h
    push Not at h
    obtain ⟨p,hm,hs⟩ := h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨p,hp,hd,hs⟩

theorem block_Ioc (n k : ℕ) :
    block (n+1) k = ∏ i ∈ Finset.Ioc n (n+k), i := by
  have hi : Finset.Ioc n (n+k) = Finset.Ico (n+1) (n+k+1) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hi, Finset.prod_Ico_eq_prod_range, show n+k+1-(n+1)=k by omega]
  rfl

/-- Equivalence with the negative answer for the open-left interval. -/
theorem answer_iff :
    (∀ a k : ℕ, 1 ≤ a → 3 ≤ k → HasSimple (block a k)) ↔
      ¬ (∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) := by
  constructor
  · rintro h ⟨k,hk,n,hn⟩
    rw [← block_Ioc] at hn
    exact (simple_iff _).mp (h (n+1) k (by omega) hk) hn
  · intro h a k ha hk
    apply (simple_iff _).mpr
    intro hv
    refine h ⟨k,hk,a-1,?_⟩
    rw [← block_Ioc, Nat.sub_add_cancel ha]
    exact hv

end Erdos137
