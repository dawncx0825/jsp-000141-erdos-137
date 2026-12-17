import JSP300.Table
namespace Erdos364
open Nat

def HeightBound : Prop :=
  ∀ {n a b : ℕ}, Triple n → Rep n a b → n*b^3 ≤ 2^114

structure Search (n a b c d : ℕ) : Prop where
  big : 1 < n
  four : 4 ∣ n
  center : Rep n a b
  next : Rep (n+1) c d
  bound : n*b^3 ≤ 2^114

def EnumerationComplete : Prop :=
  ∀ {n a b c d : ℕ}, Search n a b c d → n ∈ candidateCenters

variable {n a b c d : ℕ}

theorem Search.cap (s : Search n a b c d) : a*b^3 ≤ 2^57 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, show 57 * 2 = 114 by rfl]
  exact (show (a*b^3)^2 = n*b^3 by rw [s.center.eq]; ring).le.trans s.bound

theorem Search.kernelCap (s : Search n a b c d) : b ≤ 2^19 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.le_mul_of_pos_left _ s.center.apos).trans s.cap

theorem Search.limit (s : Search n a b c d) :
    c^2*d^3 ≤ 2^114 / b^3 + 1 := by
  rw [← s.next.eq]
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (pow_pos s.center.bpos _)).mpr s.bound) 1

theorem Search.short (s : Search n a b c d) :
    (min c d)^5 ≤ 2^114 / b^3 + 1 := by
  refine le_trans ?_ s.limit
  rw [show 5 = 2+3 by rfl, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) 2)
    (Nat.pow_le_pow_left (min_le_right _ _) 3)

theorem Triple.search (h : Triple n) (height : HeightBound) :
    ∃ a b c d, Search n a b c d := by
  obtain ⟨a,b,f⟩ := decompose (lt_trans Nat.zero_lt_one h.big) h.mid
  obtain ⟨c,d,g⟩ := decompose (Nat.succ_pos n) h.right
  exact ⟨a,b,c,d,h.big,h.four,f,g,height h f⟩

theorem noTriple_of_bounds (height : HeightBound) (complete : EnumerationComplete) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  obtain ⟨a,b,c,d,s⟩ := h.search height
  exact candidate_exclusion n (complete s) h.left
end Erdos364
