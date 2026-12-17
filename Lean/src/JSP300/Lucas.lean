import Mathlib.NumberTheory.LucasPrimality

namespace Erdos364.Lucas
open Nat

/-- Fuel bounds the depth only. The fallback is exact even when fuel runs out. -/
def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, k => a ^ k % p
  | t+1, a, k =>
    if k = 0 then 1 % p else
    (residue p t (a*a % p) (k/2) * a^(k%2)) % p

theorem residue_spec (p t a k : ℕ) : residue p t a k = a^k % p := by
  induction t generalizing a k with
  | zero => rfl
  | succ t ih =>
    rw [residue]
    split
    · subst k; simp
    · rw [ih,
        ← Nat.pow_mod, Nat.mod_mul_mod, ← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]

def Factors : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ Factors qs

theorem covers {qs : List ℕ} (h : Factors qs) {r : ℕ} (hr : r.Prime)
    (hd : r ∣ qs.prod) : r ∈ qs := by
  induction qs with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons q qs ih =>
    rw [Factors] at h
    rw [List.prod_cons, hr.dvd_mul] at hd
    exact List.mem_cons.mpr (hd.imp (prime_dvd_prime_iff_eq hr h.1).mp (ih h.2))

def check (p a t : ℕ) (qs : List ℕ) : Bool :=
  (qs.prod == p-1) && (residue p t a (p-1) == 1 % p) &&
    qs.all fun q => residue p t a ((p-1)/q) != 1 % p

theorem certify (p a t : ℕ) (qs : List ℕ) (hf : Factors qs)
    (hc : check p a t qs = true) : p.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    residue_spec] at hc
  obtain ⟨⟨he,hpow⟩,hrest⟩ := hc
  have iff (k : ℕ) : (a : ZMod p)^k = 1 ↔ a^k % p = 1 % p := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    rfl
  refine lucas_primality p a ((iff _).mpr hpow) ?_
  intro q hq hd
  rw [ne_eq, iff]
  exact hrest q (covers hf hq (he.symm ▸ hd))
end Erdos364.Lucas
