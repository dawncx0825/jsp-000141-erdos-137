import Erdos137.Cover
import Erdos137.Near

namespace Erdos137

/-- The part of the triple classification needed in the covering argument.
The starting point is used instead of the centre. -/
def Restricted (x : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 2 → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ x+t → p^2 ∣ x+t

def Classification : Prop :=
  ∀ x : ℕ, 1 ≤ x → Restricted x → x = 1 ∨ x = 2 ∨ x = 48

theorem restrictedWindow (a k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 12)
    (h : Powerful (block a k)) :
    ∃ j : ℕ, j + 2 < k ∧ Restricted (a+j) := by
  obtain ⟨j,hj,hgood⟩ := cleanTriple a k hk hk'
  refine ⟨j,hj,?_⟩
  intro t ht p hp hp5 hd
  rw [Nat.add_assoc] at hd ⊢
  by_contra hs
  have hu := hgood (j+t) (by omega) (by omega) p hp hp5 hd
  apply (simple_iff _).mp _ h
  exact ⟨p,hp,simpleOfUnique a k (j+t) p hp (by omega) hd hs hu⟩

/-- Every extension of the exceptional triple (48,49,50) up to length
seventeen contains 47 or 51. The unextended triple has simple factor 3. -/
theorem contains48 (a k j : ℕ) (hj : j+2 < k) (hs : a+j = 48)
    (hk : k ≤ 17) : HasSimple (block a k) := by
  by_cases ht : 0 < j
  · have he : a+(j-1) = 47 := by omega
    apply simpleAt (i := j-1) (p := 47) (by decide) (by omega) (by omega)
    · rw [he]
    · rw [he]; decide
  have ha : a = 48 := by omega
  subst a
  by_cases he : k = 3
  · subst k
    exact ⟨3, by decide, by decide, by decide⟩
  apply simpleAt (i := 3) (p := 17) (by decide) (by omega) (by omega) <;> decide

theorem short_of_classification (hc : Classification)
    (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) (hk' : k ≤ 12) :
    HasSimple (block a k) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨j,hj,hr⟩ := restrictedWindow a k hk hk' h
  have hh : HasSimple (block a k) := by
    rcases hc (a+j) (by omega) hr with hj' | hj' | hj'
    · exact near a k ha hk (by omega)
    · exact near a k ha hk (by omega)
    · exact contains48 a k j hj hj' (by omega)
  exact (simple_iff _).mp hh h

end Erdos137
