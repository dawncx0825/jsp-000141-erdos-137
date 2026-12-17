import UpTensorLocalRate

namespace Erdos137.Calibration
open NumberField Finset Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P α β : Type} [Field K] [NumberField K] [DecidableEq P]
  {m : P → ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (R : Ledger K P α β m) (N : ℕ)

theorem localJet_nonneg (i : P) (j : Fin (m i)) : 0 ≤ localJet M R N i j := by
  unfold localJet
  refine sum_nonneg fun u _ => ?_
  split
  · refine sum_nonneg fun a _ => mul_nonneg ?_ (R.D u a).len_pos.le
    unfold pivotSum
    refine sum_nonneg fun k _ => sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono ?_))
    refine inf_le_inf_left _ (Submodule.span_mono (Set.image_mono (Set.image_mono ?_)))
    exact fun l hl => Nat.lt_succ_of_lt hl
  · exact le_rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.localJet_nonneg
