import GeomPartition
import ShiftCarry

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Set
noncomputable section

variable {X : ℕ}

def left (s : Cell X) := if s.2 then (s.1.val:ℝ) else 1/cellCut s.1.val
def right (s : Cell X) := if s.2 then 1/cellCut s.1.val else (s.1.val:ℝ)+1

lemma split (s : Cell X) : (s.1.val:ℝ) ≤ 1/cellCut s.1.val ∧
    1/cellCut s.1.val ≤ (s.1.val:ℝ)+1 := by
  have hj := (Finset.mem_Ico.mp s.1.property).1
  have hp : (1:ℝ) ≤ s.1.val := by exact_mod_cast hj
  by_cases h3 : s.1.val = 3
  · norm_num [cellCut,h3]
  by_cases h8 : s.1.val = 8
  · norm_num [cellCut,h8]
  simp [cellCut,h3,h8]

lemma bounds (s : Cell X) : 1 ≤ left s ∧ left s ≤ right s ∧ right s ≤ X := by
  have h := Finset.mem_Ico.mp s.1.property
  have h1 : (1:ℝ) ≤ s.1.val := by exact_mod_cast h.1
  have h2 : (s.1.val:ℝ)+1 ≤ X := by exact_mod_cast (show s.1.val+1 ≤ X from h.2)
  have he := split s
  unfold left right
  split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma inside_range (s : Cell X) {u : ℝ} (hu : 0 < u) :
    inside s u ↔ left s ≤ u ∧ u < right s := by
  have hj : (0:ℝ) < s.1.val := by exact_mod_cast (Finset.mem_Ico.mp s.1.property).1
  have hc : 0 < cellCut s.1.val := by unfold cellCut; split_ifs <;> positivity
  have h1 : (1:ℝ)/u ≤ cellCut s.1.val ↔ 1/cellCut s.1.val ≤ u := by
    simpa only [one_div_one_div] using
      (one_div_le_one_div hu (one_div_pos.mpr hc))
  have h2 : cellCut s.1.val < 1/u ↔ u < 1/cellCut s.1.val := by
    simpa only [one_div_one_div] using
      (one_div_lt_one_div (one_div_pos.mpr hc) hu)
  unfold inside cellRegion left right
  split_ifs <;> simp only [Set.mem_Ioc,one_div_le_one_div hu hj,
    one_div_lt_one_div (by positivity : 0 < (s.1.val:ℝ)+1) hu,h1,h2,and_comm]

theorem atom_on {M : ℕ} (hm : (X:ℝ) < M-1) (s : Cell X) {u : ℝ}
    (hu : 0 < u) (hx : u < M-1) :
    atom M 1 (left s) (right s) u = if left s ≤ u ∧ u < right s then 1 else 0 := by
  have hM : (1:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α:=ℝ) X]
  have h := bounds s
  have he : u < M*left s := hx.trans_le (by nlinarith [h.1])
  simpa using atom_first (M:=M) (j:=1) le_rfl (by exact_mod_cast hM)
    (zero_lt_one.trans_le h.1) h.2.1 hu.le he

theorem atom_off {M : ℕ} (hm : (X:ℝ) < M-1) (s : Cell X) {u : ℝ}
    (hu : 0 < u) (hx : u < M-1) : atom M (M-1) (left s) (right s) u = 0 := by
  have h := bounds s
  have hM : (2:ℝ) ≤ M := by linarith [h.1,h.2.1,h.2.2]
  have hn : 2 ≤ M := by exact_mod_cast hM
  have he : u < M*left s := hx.trans_le (by nlinarith [h.1])
  rw [atom_first (M:=M) (j:=M-1) (by omega) (by omega)
    (zero_lt_one.trans_le h.1) h.2.1 hu.le he,Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one,
    ite_eq_right (fun h' => by nlinarith [h'.1,h.1])]

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.inside_range
#print axioms Erdos137.Shift.Band.atom_on
#print axioms Erdos137.Shift.Band.atom_off
