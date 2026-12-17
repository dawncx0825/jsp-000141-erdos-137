import ContactMixed
import ContactCombined

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  {P : Prism p F} {i : Slot p F} {u b c d x : ℝ} {B : ShiftedJet P i c d x}

namespace ShiftedJet

theorem Realizes.first_cost (h : B.Realizes u b) (a t : P.R)
    (hn : P.ev i (jetRow P i B.U B.V B.Z a t) ≠ 0) :
    firstValue u x ≤ -log ‖P.ev i (jetRow P i B.U B.V B.Z a t)‖ - B.L := by
  have he : ‖P.ev i (jetRow P i B.U B.V B.Z a t)‖ ≤ exp (-B.L)*rowSize u x := h.1.2 ⟨a,t,rfl⟩
  have hl := log_le_log (norm_pos_iff.mpr hn) he
  rw [log_mul (exp_pos _).ne' (rowSize_pos u x).ne',log_exp] at hl
  unfold firstValue
  linarith

/-- No independence of the two columns is required. This therefore also
holds when earlier stages of a filtration restrict the admissible columns. -/
theorem Realizes.second_cost (h : B.Realizes u b) (a t a' t' q : P.R)
    (hn : P.ev i (jetRow P i B.U B.V B.Z a t) ≠ 0)
    (hq : P.ev i q ≠ 0) (he : jetRow P i B.U B.V B.Z a' t' = P.eta i*q) :
    secondValue u b x ≤
      (-log ‖P.ev i (jetRow P i B.U B.V B.Z a t)‖ - B.L) + (-log ‖P.ev i q‖ - B.L) := by
  have hp := (mul_le_mul_of_nonneg_right (first_row P i B.U B.V B.Z a t)
    (norm_nonneg (P.ev i q))).trans (h.2.2 ⟨a',t',q,he,rfl⟩)
  have hl := log_le_log (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hq)) hp
  have hm : 0 < max (rowSize u x ^ 2) b :=
    lt_of_lt_of_le (pow_pos (rowSize_pos u x) 2) (le_max_left _ _)
  rw [log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hq),
    log_mul (pow_pos (exp_pos _) 2).ne' hm.ne',log_pow,log_exp] at hl
  push_cast at hl
  unfold secondValue
  linarith

end ShiftedJet
end
end Erdos137.Relative
#print axioms Erdos137.Relative.ShiftedJet.Realizes.second_cost
