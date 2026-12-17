import ShiftCarry

namespace Erdos137.Shift
open Real Finset
noncomputable section

def baseFloor (M : ℕ) (v : ℝ) := (⌊M*v⌋:ℝ) - ⌊v⌋
def displaced (M : ℕ) (v : ℝ) := (⌊M*v⌋:ℝ) - (M:ℝ)*⌊v⌋

theorem floor_sum (v : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Ico 1 M, (⌊v+i/M⌋:ℝ)) = baseFloor M v := by
  unfold baseFloor
  exact_mod_cast floor_total v hM

theorem displaced_total (v : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Ico 1 M, ((⌊v+i/M⌋:ℝ) - (⌊v⌋:ℝ))) = displaced M v := by
  rw [sum_sub_distrib,floor_sum v hM,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hM,
    Nat.cast_one,baseFloor,displaced]
  ring

theorem carry_correction (A B u : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Ico 1 M, ((carry (i/M) A B u:ℝ) - (carry 0 A B u:ℝ))) =
      displaced M (A*u) - displaced M (B*u) := by
  rw [← displaced_total _ hM,← displaced_total _ hM,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold carry
  push_cast
  ring

theorem lowCorrection (v : ℝ) (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ range N, baseFloor M (v/(M:ℝ)^(k+1))) =
      (⌊v⌋:ℝ) - ⌊v/(M:ℝ)^N⌋ := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,baseFloor,show M*(v/(M:ℝ)^(N+1))=v/(M:ℝ)^N by
      rw [pow_succ]; field_simp]
    ring

theorem lowEnd {v : ℝ} (hv : 0 ≤ v) {M N : ℕ} (hM : 1 ≤ M) (hN : v < (M:ℝ)^N) :
    baseFloor M v + (∑ k ∈ range N, baseFloor M (v/(M:ℝ)^(k+1))) = (⌊M*v⌋:ℝ) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  rw [lowCorrection _ _ _ hM,Int.floor_eq_zero_iff.mpr
    (show v/(M:ℝ)^N ∈ Set.Ico (0:ℝ) 1 from
      ⟨by positivity,(div_lt_one (by positivity)).mpr hN⟩),baseFloor]
  simp

theorem highCorrection (v : ℝ) (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ range N, displaced M ((M:ℝ)^(k+1)*v)/(M:ℝ)^(k+1)) =
      (⌊M*((M:ℝ)^N*v)⌋:ℝ)/(M:ℝ)^N - ⌊M*v⌋ := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,displaced,show (M:ℝ)^(N+1)*v = M*((M:ℝ)^N*v) by
      rw [pow_succ]; ring]
    rw [pow_succ]
    field_simp
    ring

theorem highEnd (v : ℝ) (M N : ℕ) (hM : 1 ≤ M) :
    (⌊M*v⌋:ℝ) + (∑ k ∈ range N, displaced M ((M:ℝ)^(k+1)*v)/(M:ℝ)^(k+1)) =
      M*v - Int.fract (M*((M:ℝ)^N*v))/(M:ℝ)^N := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  rw [highCorrection _ _ _ hM,Int.fract]
  field_simp
  ring

theorem correction_error (v : ℝ) (M N : ℕ) (hM : 1 ≤ M) :
    |M*v - ((⌊M*v⌋:ℝ) + ∑ k ∈ range N, displaced M ((M:ℝ)^(k+1)*v)/(M:ℝ)^(k+1))| ≤
      1/(M:ℝ)^N := by
  rw [highEnd _ _ _ hM,sub_sub_cancel,abs_of_nonneg (div_nonneg (Int.fract_nonneg _)
    (by positivity))]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.carry_correction
#print axioms Erdos137.Shift.lowEnd
#print axioms Erdos137.Shift.correction_error
