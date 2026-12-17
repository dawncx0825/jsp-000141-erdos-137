import ContactPivot
import Erdos137.MixedIntegral

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  (P : Prism p F) (i : Slot p F)

structure ShiftedJet (c d x : ℝ) where
  U : P.R
  V : P.R
  Z : P.R
  L : ℝ
  teichU : P.isTeich U
  teichV : P.isTeich V
  normU : ‖P.ev i U‖ = exp (-(L+x/2))
  normV : ‖P.ev i V‖ ≤ exp (-(L+c-x/2))
  normZ : ‖P.ev i Z‖ ≤ exp (-(L+d-x/2))

namespace ShiftedJet
variable {P i} {c d x : ℝ} (B : ShiftedJet P i c d x)

theorem norm_pos : 0 < rowNorm P i B.U B.V := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  rw [B.normU]
  exact exp_pos _

theorem first :
    rowNorm P i B.U B.V ≤ exp (-(B.L + min (x/2) (c-x/2))) := by
  apply max_le
  · rw [B.normU,exp_le_exp]
    linarith [min_le_left (x/2) (c-x/2)]
  · apply B.normV.trans
    rw [exp_le_exp]
    linarith [min_le_right (x/2) (c-x/2)]

theorem first_pivot :
    min (x/2) (c-x/2) ≤ -log (rowNorm P i B.U B.V) - B.L := by
  have h := log_le_log B.norm_pos B.first
  rw [log_exp] at h
  linarith

theorem second (hc : ComparableTeich P) (a b q : P.R)
    (he : jetRow P i B.U B.V B.Z a b = P.eta i*q) :
    rowNorm P i B.U B.V * ‖P.ev i q‖ ≤ exp (-(2*B.L + min x (min d (2*c-x)))) := by
  have hn : P.ev i B.U ≠ 0 := norm_pos_iff.mp (B.normU.symm ▸ exp_pos _)
  apply (second_row P i hc _ _ _ a b q B.teichU B.teichV hn he).trans
  have h1 := min_le_left x (min d (2*c-x))
  have h2 := (min_le_right x (min d (2*c-x))).trans (min_le_left _ _)
  have h3 := (min_le_right x (min d (2*c-x))).trans (min_le_right _ _)
  apply max_le
  · rw [sq]
    apply (mul_self_le_mul_self B.norm_pos.le B.first).trans
    rw [← exp_add,exp_le_exp]
    rcases le_total (x/2) (c-x/2) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · apply (mul_le_mul_of_nonneg_left B.normZ (norm_nonneg _)).trans
    rw [B.normU,← exp_add,exp_le_exp]
    linarith

theorem second_pivot (hc : ComparableTeich P) (a b q : P.R)
    (he : jetRow P i B.U B.V B.Z a b = P.eta i*q) (hq : P.ev i q ≠ 0) :
    min x (min d (2*c-x)) ≤
      (-log (rowNorm P i B.U B.V) - B.L) + (-log ‖P.ev i q‖ - B.L) := by
  have h := log_le_log (mul_pos B.norm_pos (norm_pos_iff.mpr hq)) (B.second hc a b q he)
  rw [log_mul B.norm_pos.ne' (norm_ne_zero_iff.mpr hq),log_exp] at h
  linarith

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.first_pivot
#print axioms Erdos137.Relative.ShiftedJet.second_pivot
