import Erdos137.WeakCore
import Erdos137.HeightCore

namespace Erdos137

def rowFactor (i j e t : ℕ) : ℕ :=
  ((if i = 1 then 2 else 1) * (if j = 1 then 3 else 1)) * (e*t)^3

def rowMask (i j e x : ℕ) : Prop :=
  (i = 2 ↔ 2 ∣ e ∨ 2 ∣ x) ∧ (j = 2 ↔ 3 ∣ e ∨ 3 ∣ x)

def rowBudget (i j t N : ℕ) : Prop :=
  N ≤ 2^44 ∨ (N^2*t^3)^5 ≤ 2^cap i j

/-- The finite, nontrivial coefficient part of the computation.
The squares with coefficient 1 have a separate certificate. -/
def CoreRows : Prop :=
  ∀ i j e t : ℕ, i ≤ 2 → j ≤ 2 → e ∣ 6 → 1 ≤ t → t < 32768 → t.Coprime 6 →
    let A := rowFactor i j e t
    A ≠ 1 → ∀ x : ℕ, 1 ≤ x → rowMask i j e x →
    let N := A*x^2
    2 ≤ N → rowBudget i j t N → Weak (N-1) → Weak (N+1) → N = 2 ∨ N = 3

private theorem saturated (n d e t x p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp6 : p ∣ 6)
    (hd : p ∣ d → n.factorization p = 1) (ht : t.Coprime 6)
    (he : n = d * (e*t)^3 * x^2) :
    min 2 (n.factorization p) = 2 ↔ p ∣ e ∨ p ∣ x := by
  have hnt : ¬p ∣ t := fun h => hp.not_dvd_one (ht.gcd_eq_one ▸ Nat.dvd_gcd h hp6)
  constructor
  · intro hs
    have hv : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    rw [he] at hv
    rcases hp.dvd_mul.mp hv with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · have := hd h
        omega
      · exact Or.inl ((hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).resolve_right hnt)
    exact Or.inr (hp.dvd_of_dvd_pow h)
  · intro h
    have hv : p^2 ∣ n := by
      rw [he]
      rcases h with h|h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          ((pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left h t) 2).trans
            (pow_dvd_pow _ (by decide : 2 ≤ 3))) _) _
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _
    have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hv
    omega

theorem coreMask (n e t x : ℕ) (hn : 0 < n) (ht : t.Coprime 6)
    (he : n = linearPart n * (e*t)^3 * x^2) :
    rowMask (min 2 (n.factorization 2)) (min 2 (n.factorization 3)) e x := by
  constructor
  · refine saturated n _ e t x 2 hn (by decide) (by decide) ?_ ht he
    unfold linearPart
    split_ifs <;> first | exact fun _ => by assumption | simp
  · refine saturated n _ e t x 3 hn (by decide) (by decide) ?_ ht he
    unfold linearPart
    split_ifs <;> first | exact fun _ => by assumption | simp

theorem capClip (i j : ℕ) : cap (min 2 i) (min 2 j) = cap i j := by
  unfold cap
  simp only [show min 2 i = 0 ↔ i = 0 by omega,show min 2 j = 0 ↔ j = 0 by omega,
    show min 2 i = 1 ↔ i = 1 by omega,show min 2 j = 1 ↔ j = 1 by omega]

theorem classifyCore (hh : HeightInput) (hr : CoreRows)
    (sq : ∀ a x : ℕ, 1 ≤ a → Restricted a → a+1 = x^2 → a+1 ≤ 2^68 → a = 48) :
    Classification := by
  intro a ha h
  obtain ⟨e,t,x,he,ht,hc,hx,hf⟩ := weakCore (a+1) (by omega) (h 1 (by decide))
  have htd : t^3 ∣ a+1 := by
    rw [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 3) _) _
  obtain ⟨hu,hb⟩ := coreBound hh a t ha h ht.ne' hc htd
  let i := min 2 ((a+1).factorization 2)
  let j := min 2 ((a+1).factorization 3)
  have hm : rowMask i j e x := coreMask (a+1) e t x (by omega) hc hf
  have hn : a+1 = rowFactor i j e t * x^2 := by
    unfold rowFactor i j
    simp only [show ∀ v : ℕ, min 2 v = 1 ↔ v = 1 by intro v; omega]
    exact hf
  by_cases hs : rowFactor i j e t = 1
  · rw [hs, one_mul] at hn
    exact .inr (.inr (sq a x ha h hn (boundedCenter hh a ha h)))
  have hrb : rowBudget i j t (a+1) := by
    unfold rowBudget i j
    rw [capClip]
    exact hb.imp_left Nat.le_of_lt
  have hn₁ := hr i j e t (min_le_left _ _) (min_le_left _ _) he ht hu hc hs x hx hm
  dsimp only at hn₁
  rw [← hn] at hn₁
  have hw : Weak (a+1-1) := by rw [Nat.add_sub_cancel]; exact h 0 (by decide)
  have := hn₁ (by omega) hrb hw (h 2 (by decide))
  omega

end Erdos137
#print axioms Erdos137.classifyCore
