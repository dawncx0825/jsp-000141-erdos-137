import ShiftUnitPair

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar.Sink Finset Pair
noncomputable section
variable {X M : ℕ} {S : Type} [Fintype S]
  (hm : M.Prime) (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ) (V : S → ℕ → Cell X → ℝ)

def coreRows (s : S) : Rows := fun j => fixed (V s j)

theorem core_stationary (f : S → ℕ) : stationary M X (weighted (coreRows V) f) := by
  intro j _
  exact compact.sum univ _ fun s _ => (compact_fixed (V s j)).scale (f s)

def ledger (hm : M.Prime) (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ) (V : S → ℕ → Cell X → ℝ) :
    Book err (Bool × Cell X) S where
  leaf z := entry hm h z (unitProbe hm h z)
  pair z s := entry hm h z (coreProbe (V s))
  C f := W M 1 X (weighted (coreRows V) f)
  W b f t := W M 1 (max X t) (mixedRows (unitTest hm h) (coreRows V) b f)
  cz := weighted_cz M hx _
  wz t := by
    have hy := hx.trans (le_max_left (X:ℝ) t)
    rw [mixed_zero M hy,weighted_cz M hy]
  cs Z f := weighted_cs M hx _ f Z
  polar b f t := by
    have hy := hx.trans (le_max_left (X:ℝ) t)
    rw [mixed_zero M hy,mixed_cost M hy,
        (core_stationary (M:=M) V f).W_eq hx (le_max_left (X:ℝ) t)]
    rfl

def corePrice (M : ℕ) := ∑ s, ∑ z, |normPair M X (coreRows V s) (coreRows V z)|

theorem corePrice_nonneg (M : ℕ) : 0 ≤ corePrice V M := by unfold corePrice; positivity

theorem ledger_bound : (ledger hm hx h V).CoreBound (corePrice V M) := by
  intro w f hf
  change W M 1 X (weighted (coreRows V) f) ≤ _
  rw [weighted_cost M hx,corePrice,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm |normPair _ _ _ _|]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (f i:ℝ)*f j),sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (hf i) (hf j))
    (abs_nonneg _)

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.ledger
#print axioms Erdos137.Shift.Band.ledger_bound
