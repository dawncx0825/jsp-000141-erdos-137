import Erdos137.Near

namespace Erdos137

/-- The next multiple of p is inside the block, and the next multiple
of p squared is strictly beyond the block. -/
theorem hitOfRemainder (n k p : ℕ) (hp : p.Prime) (hk : k ≤ p)
    (h1 : p-k ≤ n%p) (h2 : n%(p*p) < p*p-k) : HasSimple (block (n+1) k) := by
  let j := p - 1 - n%p
  have hr := Nat.mod_lt n hp.pos
  have hj : j < k := by unfold j; omega
  apply simpleAt hp hj hk
  · have he : n%p + (1+j) = p := by unfold j; omega
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_assoc, ← Nat.mod_add_mod, he, Nat.mod_self]
  · intro hd
    have ht : n%(p*p) + (1+j) < p*p := by omega
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [pow_two, Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt ht] at hm
    omega

end Erdos137
