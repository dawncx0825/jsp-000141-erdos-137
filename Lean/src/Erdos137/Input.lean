import Erdos137.BlockStable

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators Matrix

namespace Erdos137.Beal
noncomputable section

/-- All non-geometric hypotheses for the construction. No spectral
inequality is included. The stability margin is a real inequality. -/
structure BlockData where
  a : ℕ
  m : ℕ
  ha : 1 ≤ a
  power : Powerful (block a (m+1))
  j : ℕ → ℕ
  peak : ∀ p, j p ≤ m ∧ ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p
  u : ℕ → ℝ
  hu : ∀ i, 0 ≤ u i
  l : ℝ
  r : ℝ
  hl : 0 ≤ l
  bounds : ∀ i ≤ m, l ≤ u i ∧ u i ≤ r
  b : Band
  margin : 2*b.width < l*(Real.log (block a (m+1)) - Real.log m.factorial -
    Real.log (primorial m)) - 2*(r*Real.log (a+m : ℕ))

variable (K : Type) [Field K] [NumberField K]

def intRow (X n : ℤ) : Fin 2 → 𝓞 K := ![(n : 𝓞 K)*X, (n : 𝓞 K)]

omit [NumberField K] in
theorem intRow_val (X n : ℤ) : (fun i => (intRow K X n i : K)) = point X n := by
  funext i
  fin_cases i <;> simp [intRow,point]

theorem intRow_ne (X n : ℤ) (hn : n ≠ 0) : intRow K X n ≠ 0 := by
  intro he
  have h := congrFun he 1
  simp [intRow,hn] at h

def rows {d : ℕ} (X n : ℤ) (pad : Fin d → Fin 2 → ℤ) :
    Matrix (Fin (d+1) ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  Matrix.of (Sum.elim (Fin.cases (intRow K X n) (fun t i => (pad t i : 𝓞 K))) (fun _ _ => 0))

theorem row_slot {d : ℕ} (X n : ℤ) (pad : Fin d → Fin 2 → ℤ)
    (τ : Gal(K/ℚ)) (i : Fin 2) :
    (rows K X n pad (.inl 0) i : K) = τ (intRow K X n i : K) := by
  fin_cases i <;> simp [rows, intRow]

def blockInput (B : BlockData) (n : ℤ) (hn : n ≠ 0) {d : ℕ}
    (pad : Fin d → Fin 2 → ℤ) : Input K where
  band := B.b
  x := intRow K (B.a+B.m) n
  x_ne_zero := intRow_ne K _ n hn
  flag := blockFlag B.a B.m B.j B.u B.hu
  fits := by
    intro v
    rw [intRow_val]
    exact blockFlagFits B.a B.m B.ha B.j B.u B.hu n (by exact_mod_cast hn) v
  stable := blockFlagStable K B.a B.m B.ha B.power B.j B.peak B.u B.hu
    B.l B.r B.hl B.bounds B.b B.margin
  finite := blockFlagFinite K B.a B.m B.ha B.j (fun p => (B.peak p).1) B.u B.hu
  m := d+1
  L := rows K (B.a+B.m) n pad
  slot := fun _ => .inl 0
  slot_eq := row_slot K _ n pad
  Ldummy := by intro i j; rfl

end
end Erdos137.Beal
