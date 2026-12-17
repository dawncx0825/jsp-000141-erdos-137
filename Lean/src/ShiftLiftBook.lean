import ShiftBook

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar.Sink Finset Pair
noncomputable section
variable {X M : ℕ} {S J : Type} [Fintype S] [Fintype J]

/-- Keep all the entries involving an extended row. The compact block
can distinguish rows that project to the same cyclotomic label. -/
def quadratic (K : S → S → ℝ) (f : S → ℕ) := ∑ s, ∑ r, (f s:ℝ)*f r*K s r
def size (K : S → S → ℝ) := ∑ s, ∑ r, |K s r|

theorem size_nonneg (K : S → S → ℝ) : 0 ≤ size K := by unfold size; positivity

def replaceCore (P : Book err J S) (K : S → S → ℝ) : Book err J S where
  leaf := P.leaf
  pair := P.pair
  C := quadratic K
  W b f t := P.W b f t - P.C f + quadratic K f
  cz := by simp [quadratic]
  wz t := by simp [P.wz,P.cz,quadratic]
  cs Z f := by
    simp only [quadratic,Nat.cast_mul,mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring
  polar b f t := by
    rw [P.polar b f t,P.cz]
    simp only [quadratic,Pi.zero_apply,Nat.cast_zero,zero_mul,sum_const_zero]
    ring

theorem replace_bound (P : Book err J S) (K : S → S → ℝ) :
    (replaceCore P K).CoreBound (size K) := by
  intro w f hf
  change quadratic K f ≤ _
  rw [quadratic,size,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm |K i j|]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (f i:ℝ)*f j),sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (hf i) (hf j))
    (abs_nonneg _)

variable (hm : M.Prime) (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ)
  (V : S → ℕ → Cell X → ℝ) (K : S → S → ℝ)

abbrev fullBook := replaceCore (ledger hm hx h V) K

theorem fullBook_rows (b : Bool × Cell X → ℕ) (f : S → ℕ) (t : ℝ) :
    (fullBook hm hx h V K).W b f t =
      W M 1 (max X t) (extensionTest hm h b) + quadratic K f +
        ∑ z, ∑ s, (2*(b z:ℝ)*f s) *
          normPair M (max X t) (unitTest hm h z) (coreRows V s) := by
  rw [(fullBook hm hx h V K).polar]
  have he : (fullBook hm hx h V K).W b 0 t = W M 1 (max X t) (extensionTest hm h b) := by
    change W M 1 (max X t) (mixedRows (unitTest hm h) (coreRows V) b 0) -
      W M 1 X (weighted (coreRows V) 0) + quadratic K 0 = _
    rw [mixed_zero M (hx.trans (le_max_left (X:ℝ) t)),weighted_cz M hx]
    simp [quadratic]; rfl
  rw [he]
  rfl

theorem fullBook_leaf (z : Bool × Cell X) (t : ℝ) :
    err ((fullBook hm hx h V K).leaf z) t = W M 1 (max X t) (unitTest hm h z) := rfl

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.fullBook_rows
#print axioms Erdos137.Shift.Band.fullBook_leaf
#print axioms Erdos137.Shift.Band.replace_bound
