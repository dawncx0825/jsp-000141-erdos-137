import PriceStrip
import UpCells
import ShiftFixed

namespace Erdos137.Price
open Erdos137.Relative Erdos137.Up Erdos137.Shift Erdos137.Shift.Band Erdos137.Shift.Pair
open Real MeasureTheory Set Finset
open scoped Classical
noncomputable section

variable {X D p : ℕ} (c : Cell X → ℝ)

def cellRate (p D : ℕ) (t : ℝ) :=
  ∑ m ∈ Finset.range (D+1), (fixed c).eval ((p:ℝ)^m/t)/(p:ℝ)^m

private theorem fixed_mul_unit {u : ℝ} (hu : 0 < u) :
    (fixed c).eval u * (fixed (fun _ : Cell X => 1)).eval u = (fixed c).eval u := by
  by_cases h : 1 ≤ u ∧ u < X
  · rw [fixed_inside (fun _ : Cell X => 1) h.1 h.2 _ (inside_current h.1 h.2),mul_one]
  rw [fixed_outside c hu (by grind),zero_mul]

theorem cells_eval (hp : p.Prime) (hx : 1 ≤ X) (hd : X < p^(D+1)) :
    Eval (1/(p:ℝ)) 1 (cellRate c p D) (∑ s, cellMass s*c s) := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hl : 1/(p:ℝ) ≤ 1 := div_le_self zero_le_one hp1
  have hc : contact 1 X (fixed c).eval (fixed (fun _ : Cell X => 1)).eval 1 =
      ∑ s, cellMass s*c s := by
    rw [contact,← (weighted_cells h1 le_rfl c).val]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h1]
    intro u hu
    have hu' := zero_lt_one.trans_le hu.1
    simp only [Nat.cast_one,div_one,fixed_mul_unit c hu']
    rcases lt_or_ge u (X:ℝ) with h|h
    · rw [eval_cell hu.1 h,fixed_inside c hu.1 h _ (inside_current hu.1 h)]
    rw [eval_beyond h,fixed_outside c hu' (.inr h),zero_div]
  have he := strips hp X (fixed c) (fixed (fun _ : Cell X => 1)) h1
    (fun _ hu h => fixed_outside _ hu (.inl h)) (Nat.zero_le D) (by exact_mod_cast hd)
  simp only [Nat.sub_zero,Nat.add_zero,pow_zero,hc] at he
  have eq : Set.EqOn (fun t => ∑ s ∈ Finset.range (D+1),
      sample p X (fixed c) s t * sample p X (fixed (fun _ : Cell X => 1)) s t / (p:ℝ)^s)
      (cellRate c p D) (Set.uIcc (1/(p:ℝ)) 1) := by
    rw [uIcc_of_le hl]
    intro t ht
    have ht' : 0 < t := (by positivity : 0 < 1/(p:ℝ)).trans_le ht.1
    refine sum_congr rfl fun s _ => ?_
    have h₀ : 0 < (p:ℝ)^s/t := by positivity
    unfold sample
    split
    · rw [fixed_mul_unit c h₀]
    next h => rw [fixed_outside c h₀ (.inr (not_le.mp h).le),zero_mul]
  refine ⟨(intervalIntegrable_congr (eq.mono uIoc_subset_uIcc)).mp he.int,?_⟩
  rw [← intervalIntegral.integral_congr eq]
  exact he.val

end
end Erdos137.Price
#print axioms Erdos137.Price.cells_eval
