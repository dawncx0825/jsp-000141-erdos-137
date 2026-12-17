import GeomTrace
import ContactFinite

namespace Erdos137.Relative
open Real Finset
open scoped Classical
noncomputable section

/-- In reciprocal frequency, only cells 3 and 8 require a split.
The false half has zero width on every other cell. -/
def cellCut (j : ℕ) : ℝ :=
  if j=3 then 3/10 else if j=8 then 3/25 else 1/((j:ℝ)+1)

def cellWidth (j : ℕ) (b : Bool) :=
  if b then 1/(j:ℝ) - cellCut j else cellCut j - 1/((j:ℝ)+1)

def cellOrder (j : ℕ) (b : Bool) : ℕ :=
  if j<3 ∨ j=3 ∧ b=true then 2 else if j<8 ∨ j=8 ∧ b=true then 1 else 0

def cellRegion (j : ℕ) (b : Bool) : Set ℝ :=
  if b then Set.Ioc (cellCut j) (1/(j:ℝ)) else Set.Ioc (1/((j:ℝ)+1)) (cellCut j)

theorem cell_width_nonneg {j : ℕ} (hj : 1 ≤ j) (b : Bool) : 0 ≤ cellWidth j b := by
  have h : 0 < (j:ℝ) := by exact_mod_cast hj
  by_cases h3 : j=3
  · subst j; cases b <;> norm_num [cellWidth,cellCut]
  by_cases h8 : j=8
  · subst j; cases b <;> norm_num [cellWidth,cellCut]
  cases b
  · simp [cellWidth,cellCut,h3,h8]
  · simp only [cellWidth,cellCut,h3,h8,ite_true,ite_false]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h (by linarith))

theorem cell_order_le {j : ℕ} (hj : 1 ≤ j) (b : Bool) : cellOrder j b ≤ 2*(j%9) := by
  unfold cellOrder
  by_cases hj' : j < 9
  · rw [Nat.mod_eq_of_lt hj']; split_ifs <;> omega
  · split_ifs <;> omega

theorem cell_value {j : ℕ} (hj : 1 ≤ j) (b : Bool) {t : ℝ} (ht : t ∈ cellRegion j b) :
    Mixed.profile t = cellOrder j b := by
  have hh : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 1/(j:ℝ) ≤ 1 := div_le_self zero_le_one hh
  have high : 3/10 < t → t ≤ 1 → Mixed.profile t = 2 := by
    intro h ht1
    have h' : 3/25 < t := by linarith
    norm_num [Mixed.profile,Mixed.layer,Set.indicator,Set.mem_Ioc,h,h',ht1]
  have mid : 3/25 < t → t ≤ 3/10 → Mixed.profile t = 1 := by
    intro h ht1
    have h' : t ≤ 1 := by linarith
    norm_num [Mixed.profile,Mixed.layer,Set.indicator,Set.mem_Ioc,h,ht1.not_gt,h']
  have low : t ≤ 3/25 → Mixed.profile t = 0 := by
    intro h
    have h' : t ≤ 3/10 := by linarith
    norm_num [Mixed.profile,Mixed.layer,Set.indicator,Set.mem_Ioc,h.not_gt,h'.not_gt]
  by_cases h3 : j=3
  · subst j
    cases b <;> norm_num [cellRegion,cellCut,cellOrder] at ht ⊢
    · apply mid <;> linarith [ht.1,ht.2]
    · apply high <;> linarith [ht.1,ht.2]
  by_cases h8 : j=8
  · subst j
    cases b <;> norm_num [cellRegion,cellCut,cellOrder] at ht ⊢
    · exact low ht.2
    · apply mid <;> linarith [ht.1,ht.2]
  cases b
  · simp [cellRegion,cellCut,h3,h8] at ht
  · simp only [cellRegion,cellCut,h3,h8,ite_true,ite_false,Set.mem_Ioc] at ht
    have hu := (le_div_iff₀ (by linarith : 0 < (j:ℝ))).mp ht.2
    have hl := (div_lt_iff₀ (by linarith : 0 < (j:ℝ)+1)).mp ht.1
    have ht0 := (by positivity : 0 < 1/((j:ℝ)+1)).trans ht.1
    have ht1 := ht.2.trans h1
    by_cases ha : j < 3
    · have h : (j:ℝ) ≤ 2 := by exact_mod_cast (by omega : j ≤ 2)
      simpa [cellOrder,ha] using high (by nlinarith) ht1
    by_cases hb : j < 8
    · have h : (j:ℝ) ≤ 7 := by exact_mod_cast (by omega : j ≤ 7)
      have h' : 4 ≤ (j:ℝ) := by exact_mod_cast (by omega : 4 ≤ j)
      simpa [cellOrder,ha,h3,hb] using mid (by nlinarith) (by nlinarith)
    have h : 9 ≤ (j:ℝ) := by exact_mod_cast (by omega : 9 ≤ j)
    simpa [cellOrder,ha,h3,hb,h8] using low (by nlinarith)

abbrev Cell (X : ℕ) := ↥(Ico 1 X) × Bool

def cellMass {X : ℕ} (s : Cell X) := cellWidth s.1.val s.2
def cellA {X : ℕ} (s : Cell X) := (cellOrder s.1.val s.2:ℝ)
def cellT {X : ℕ} (s : Cell X) := ((s.1.val%9:ℕ):ℝ)

theorem sum_cells {X : ℕ} (f : ℕ → Bool → ℝ) :
    (∑ s : Cell X, f s.1.val s.2) = ∑ j ∈ Ico 1 X, (f j false + f j true) := by
  rw [Fintype.sum_prod_type,← sum_attach (Ico 1 X)]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,add_comm]

theorem cell_trace {X : ℕ} (hX : 1 ≤ X) (f : ℝ → ℝ) :
    (∑ s : Cell X, cellMass s * f (cellT s)) =
      ∫ u in (1:ℝ)..(X:ℝ), f (Trace.carry u)/u^2 := by
  unfold cellMass cellT
  rw [carry_weight hX (fun i => f i),sum_cells (fun j b => cellWidth j b * f ((j%9:ℕ):ℝ))]
  apply sum_congr rfl
  intro j _
  simp only [cellWidth,traceWidth,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem cell_order {X : ℕ} (hX : 9 ≤ X) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ s : Cell X, cellMass s * f (cellA s)) = (3/10-3/25)*f 1 + (1-3/10)*f 2 := by
  unfold cellMass cellA
  rw [sum_cells (fun j b => cellWidth j b * f (cellOrder j b))]
  rw [← sum_subset (Ico_subset_Ico_right hX)]
  · rw [show Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
    norm_num [cellWidth,cellOrder,cellCut,hf]
    ring
  · intro j _ hj
    have h : 9 ≤ j := by simp only [mem_Ico] at *; omega
    simp [cellOrder,show ¬j<3 by omega,show ¬j<8 by omega,show j≠3 by omega,show j≠8 by omega,hf]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.cell_value
#print axioms Erdos137.Relative.cell_trace
#print axioms Erdos137.Relative.cell_order
