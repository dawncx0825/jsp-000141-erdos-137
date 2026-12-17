import ScalarPhysical

namespace Erdos137.Scalar.Sink
open Real MeasureTheory Finset Erdos137.Relative Erdos137.Shift.Band
noncomputable section
variable {X M : ℕ} {J L : Type}

theorem log_cells (hX : 1 ≤ X) : ∑ t : Cell X, log (right t / left t) = log X := by
  have h (t : Cell X) : log (right t / left t) = log (right t) - log (left t) := by
    have h := bounds t
    exact log_div (zero_lt_one.trans_le (h.1.trans h.2.1)).ne' (zero_lt_one.trans_le h.1).ne'
  let l := fun j : ℕ => log (j:ℝ)
  have he : (∑ j ∈ Ico 1 X, (l (j+1)-l j)) = log X := by
    rw [sum_Ico_eq_sub _ hX,sum_range_sub,sum_range_sub]
    simp [l]
  conv_rhs => rw [← he]
  rw [Fintype.sum_prod_type, ← Finset.sum_attach (Ico 1 X)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,h,h]
  simp [l,left,right]
  ring

variable [Fintype J] [MeasurableSpace (J × Cell X)] [MeasurableSingletonClass (J × Cell X)]
    [Countable L] [MeasurableSpace L] [MeasurableSingletonClass L]

def pairCost (R : Rule X M L) (T D : Request (J × Cell X) (Bool × Cell X) (L × ℝ))
    (w k : ℕ) (b : J → Bool) :=
  ∑ j, ∑ t : Cell X, ∑ same : Bool,
    ∫ u in left t..right t,
      inner same (fun v => T.crossCharge D w k ((j,t),R.side (if same then b j else !(b j)),v)) X u

theorem pairCost_le (R : Rule X M L) (Y : ℝ)
    (T D : Request (J × Cell X) (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (hz : D.Z = T.Z)
    (w k : ℕ) (b : J → Bool) (hX : 1 ≤ X) (hM : 2*(X:ℝ) ≤ M-1) :
    pairCost R T D w k b ≤ (Fintype.card J:ℝ) *
      (20*(T.Z:ℝ)^2*Fintype.card (Bool × Cell X)*log X/((M:ℝ)-1)) := by
  unfold pairCost
  have he (j : J) (t : Cell X) (same : Bool) :=
    (physical R Y T D ht hd hz w k (j,t) t (if same then b j else !(b j)) same hM).2
  refine (sum_le_sum (fun j _ => sum_le_sum (fun t _ =>
    sum_le_sum (fun same _ => he j t same)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← mul_sum,← sum_mul,log_cells hX]
  ring

end
end Erdos137.Scalar.Sink
