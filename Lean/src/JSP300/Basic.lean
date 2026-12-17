/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

-- Definitions extracted from FormalConjecturesForMathlib/Data/Nat/Full.lean.
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

namespace Erdos364
open Nat

theorem powerful_iff {n : ℕ} : Powerful n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n := by
  constructor
  · intro h p hp hd
    by_cases hn : n = 0
    · simp [hn]
    exact h p (mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  · intro h p hp
    exact h p (mem_primeFactors.mp hp).1 (mem_primeFactors.mp hp).2.1

theorem endpoints : Powerful 0 ∧ Powerful 1 := by simp [Powerful, Full]

theorem obstruction {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) :
    ¬ Powerful n := fun h => hs (powerful_iff.mp h p hp hd)

theorem mod_four {n : ℕ} (h : Powerful n) : n % 4 ≠ 2 := by
  intro hm
  exact obstruction prime_two (by omega : 2 ∣ n) (by norm_num; omega) h

structure Triple (n : ℕ) : Prop where
  big : 1 < n
  left : Powerful (n-1)
  mid : Powerful n
  right : Powerful (n+1)

theorem Triple.four {n : ℕ} (h : Triple n) : 4 ∣ n := by
  have := h.big
  have hl := mod_four h.left
  have hm := mod_four h.mid
  have hr := mod_four h.right
  omega

theorem centered : (∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2)) ↔
    ∃ n, Triple n := by
  constructor
  · rintro ⟨n,h,g,k⟩
    have := mod_four k
    exact ⟨n+1, by omega, by simpa, g, k⟩
  · rintro ⟨n,h⟩
    have := h.big
    exact ⟨n-1,h.left,by rw [show n-1+1=n by omega]; exact h.mid,
      by rw [show n-1+2=n+1 by omega]; exact h.right⟩

theorem consecutive_coprime (n : ℕ) : n.Coprime (n+1) :=
  Nat.coprime_self_add_right.mpr (by simp)

theorem powerful_valuation {n p : ℕ} (hn : 0 < n) (h : Powerful n) (hp : p.Prime) :
    n.factorization p = 0 ∨ 2 ≤ n.factorization p := by
  by_cases hd : p ∣ n
  · exact .inr ((hp.pow_dvd_iff_le_factorization hn.ne').mp (powerful_iff.mp h p hp hd))
  exact .inl (factorization_eq_zero_of_not_dvd hd)

structure Rep (n a b : ℕ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  sf : Squarefree b
  eq : n = a^2 * b^3

theorem decompose {n : ℕ} (hn : 0 < n) (h : Powerful n) : ∃ a b, Rep n a b := by
  obtain ⟨b,t,hb,ht,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : b ∣ t := by
    apply (factorization_prime_le_iff_dvd hb.ne' ht.ne').mp
    intro p hp
    have hv := powerful_valuation hn h hp
    have hu := (Nat.squarefree_iff_factorization_le_one hb.ne').mp hs p
    rw [← he, factorization_mul (pow_ne_zero 2 ht.ne') hb.ne', factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
    omega
  obtain ⟨a,rfl⟩ := hd
  refine ⟨a,b, Nat.pos_of_ne_zero (fun ha => ?_),hb,hs,?_⟩
  · simp [ha] at ht
  · rw [← he]; ring

theorem Rep.val {n a b : ℕ} (h : Rep n a b) (p : ℕ) :
    n.factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [h.eq, factorization_mul (pow_ne_zero 2 h.apos.ne') (pow_ne_zero 3 h.bpos.ne'),
    factorization_pow, factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

theorem Rep.parity {n a b : ℕ} (h : Rep n a b) (p : ℕ) :
    b.factorization p = n.factorization p % 2 := by
  have := (Nat.squarefree_iff_factorization_le_one h.bpos.ne').mp h.sf p
  rw [h.val]; omega

theorem Rep.unique {n a b c d : ℕ} (h : Rep n a b) (g : Rep n c d) :
    a = c ∧ b = d := by
  have e : b = d := eq_of_factorization_eq h.bpos.ne' g.bpos.ne'
    (fun p => (h.parity p).trans (g.parity p).symm)
  subst d
  refine ⟨eq_of_factorization_eq h.apos.ne' g.apos.ne' ?_, rfl⟩
  intro p
  have := (h.val p).symm.trans (g.val p)
  omega
end Erdos364
