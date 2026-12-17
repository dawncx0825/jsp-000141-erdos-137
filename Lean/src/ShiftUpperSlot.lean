import ShiftUpperSaw

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j n : ℕ}

def carryAvg (M : ℕ) (A B u : ℝ) :=
  (∑ i ∈ Ico 1 M, (carry (label M i) A B u:ℝ)) / (M-1:ℝ)

theorem carryAvg_eq (hM : M.Prime) (A B u : ℝ) :
    carryAvg M A B u = (baseFloor M (A*u) - baseFloor M (B*u))/(M-1:ℝ) - ⌊(A-B)*u⌋ := by
  have h : (1:ℝ) < M := by exact_mod_cast hM.one_lt
  have hm : 1 ≤ M := hM.pos
  have hs (v : ℝ) : ∑ i ∈ Ico 1 M, (⌊v+label M i⌋:ℝ) = baseFloor M v := by
    rw [← floor_sum v hm]
    refine sum_bij (fun i _ => M-i) ?_ ?_ ?_ ?_
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico]; omega
    · intro i hi
      rw [mem_Ico] at hi
      exact ⟨M-i,mem_Ico.mpr (by omega),by omega⟩
    · intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le,sub_div,div_self (by linarith : (M:ℝ) ≠ 0),label]
  simp only [carryAvg,carry,Int.cast_sub,sum_sub_distrib,hs,sum_const,Nat.card_Ico,
    nsmul_eq_mul,Nat.cast_sub hm,Nat.cast_one]
  have hn := sub_pos.mpr h
  field_simp

theorem carryAvg_displaced (hM : M.Prime) (A B u : ℝ) :
    carryAvg M A B u = (carry 0 A B u:ℝ) +
      (displaced M (A*u) - displaced M (B*u))/(M-1:ℝ) := by
  rw [carryAvg_eq hM]
  simp only [carry,Int.cast_sub,add_zero,baseFloor,displaced]
  have h : (1:ℝ) < M := by exact_mod_cast hM.one_lt
  have hn := sub_pos.mpr h
  field_simp
  ring

theorem high_fract (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hn : ¬ M ∣ n) :
    Int.fract (n*label M j) = label M ((n*j)%M) := by
  have h : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hn' : 0 < (n*j)%M := Nat.pos_of_ne_zero fun hz =>
    (Nat.not_dvd_of_pos_of_lt hj hm) ((hM.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left hn)
  have hp : (0:ℝ) < ↑((n*j)%M) := by exact_mod_cast hn'
  let q : ℕ := n*j/M
  apply Int.fract_eq_iff.mpr
  unfold label
  refine ⟨sub_nonneg.mpr ((div_le_one h).mpr (by exact_mod_cast (Nat.mod_lt (n*j) hM.pos).le)),
    sub_lt_self _ (by positivity), (n:ℤ)-1-↑q, ?_⟩
  push_cast
  have ht : (M:ℝ)*↑q + ↑((n*j)%M) = n*j := by exact_mod_cast Nat.div_add_mod (n*j) M
  field_simp
  linarith

theorem high_zero (hM : M.Prime) (j : ℕ) (hn : M ∣ n) : Int.fract (n*label M j) = 0 := by
  obtain ⟨k,rfl⟩ := hn
  have h : (0:ℝ) < M := by exact_mod_cast hM.pos
  have he : (↑(M*k):ℝ)*label M j = (↑((M:ℤ)*k-k*j):ℝ) := by
    unfold label
    push_cast
    field_simp
  rw [he,Int.fract_intCast]

def upperSlot (M j n : ℕ) (A B u : ℝ) :=
  if M ∣ n then carryAvg M A B (n*u) else (carry (label M ((n*j)%M)) A B (n*u):ℝ)
def upper (M j : ℕ) (A B X u : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊X/u⌋₊, Λ n / n * upperSlot M j n A B u

theorem upperSlot_eq (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (n : ℕ) (A B u : ℝ) :
    upperSlot M j n A B u = (carry (Int.fract (n*label M j)) A B (n*u):ℝ) +
      if M ∣ n then (displaced M (A*(n*u)) - displaced M (B*(n*u)))/(M-1:ℝ) else 0 := by
  unfold upperSlot
  split
  next hn => rw [high_zero hM j hn,carryAvg_displaced hM]
  next hn => rw [add_zero,high_fract hM hj hm hn]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.upperSlot_eq
