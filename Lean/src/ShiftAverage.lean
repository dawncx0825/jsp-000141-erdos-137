import ShiftScale
import ShiftCarry

namespace Erdos137.Shift
open Real MeasureTheory Finset
noncomputable section

def meanCarry (M A B u : ℝ) := batch M A B (fun t => (⌊t*u⌋₊:ℝ))

variable {M A B a X : ℝ}

theorem Good.avg_floor (hm : 1 ≤ M) (hA : 0 < A) (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) :
    Good a X (fun u => avg M (fun t => (⌊t*u⌋₊:ℝ)) A)
      (avg M (fun t => baseB (t*X)) A) (avg M (fun t => t*baseR (t*X)) A) := by
  have hAa : A*a ≤ 1 := (le_mul_of_one_le_left (mul_pos hA ha).le hm).trans (by rwa [← mul_assoc])
  have h1 := Good.floor hA ha hx hAa
  have h2 := Good.floor (mul_pos (zero_lt_one.trans_le hm) hA) ha hx hs
  by_cases he : M = 1
  · simpa only [avg,he,ite_true] using h1
  simp only [avg,ite_eq_right he]
  exact (h2.sub h1).div (M-1)

theorem moments (hm : 1 ≤ M) (hb : 0 < B) (ha : B < A) (hl : 0 < a)
    (hx : a ≤ X) (hs : M*A*a ≤ 1) :
    Good a X (meanCarry M A B) (logMoment M A B X) (rankMoment M A B X) := by
  have h1 := Good.avg_floor hm (hb.trans ha) hl hx hs
  have h2 := Good.avg_floor hm hb hl hx ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha.le (zero_le_one.trans hm)) hl.le).trans hs)
  have h3 := Good.floor (sub_pos.mpr ha) hl hx (by
    have h := le_mul_of_one_le_left (mul_pos (hb.trans ha) hl).le hm
    rw [← mul_assoc] at h
    exact (mul_le_mul_of_nonneg_right (sub_le_self A hb.le) hl.le).trans (h.trans hs))
  exact (h1.sub h2).sub h3

lemma floor_nat {u : ℝ} (hu : 0 ≤ u) : (⌊u⌋₊:ℝ) = (⌊u⌋:ℝ) := by
  rw [← Int.cast_natCast,Int.natCast_floor_eq_floor hu]

lemma meanCarry_one (hb : 0 < B) (ha : B < A) {u : ℝ} (hu : 0 ≤ u) :
    meanCarry 1 A B u = carry 0 A B u := by
  simp only [meanCarry,batch,avg,ite_true,carry,Int.cast_sub,add_zero]
  rw [floor_nat (mul_nonneg (hb.trans ha).le hu),floor_nat (mul_nonneg hb.le hu),
    floor_nat (mul_nonneg (sub_nonneg.mpr ha.le) hu)]

lemma meanCarry_slots {m : ℕ} (hm : 1 < m) (hb : 0 < B) (ha : B < A) {u : ℝ} (hu : 0 ≤ u) :
    meanCarry m A B u = (∑ i ∈ Ico 1 m, (carry (i/m) A B u : ℝ))/(m-1:ℝ) := by
  have hi : (1:ℝ) < m := by exact_mod_cast hm
  have h1 := mul_nonneg (hb.trans ha).le hu
  have h2 := mul_nonneg hb.le hu
  have h3 := mul_nonneg (sub_nonneg.mpr ha.le) hu
  rw [← Int.cast_sum,carry_total A B u hm.le]
  simp only [meanCarry,batch,avg,ite_eq_right hi.ne',mul_assoc (m:ℝ),Int.cast_sub,
    Int.cast_mul,Int.cast_natCast,Int.cast_one]
  rw [floor_nat h1,floor_nat h2,floor_nat h3,
    floor_nat (mul_nonneg (Nat.cast_nonneg _) h1),floor_nat (mul_nonneg (Nat.cast_nonneg _) h2)]
  field_simp [sub_ne_zero.mpr hi.ne']

theorem meanCarry_range {m : ℕ} (hm : 1 ≤ m) (hb : 0 < B) (ha : B < A)
    {u : ℝ} (hu : 0 ≤ u) : meanCarry m A B u ∈ Set.Icc (0:ℝ) 1 := by
  rcases hm.eq_or_lt with h|h
  · subst m
    rw [Nat.cast_one,meanCarry_one hb ha hu]
    rcases binary 0 A B u with h|h <;> simp [h]
  rw [meanCarry_slots h hb ha hu]
  have hi : (1:ℝ) < m := by exact_mod_cast h
  have hr (i : ℕ) : (carry (i/m) A B u:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    rcases binary (i/m) A B u with he|he <;> simp [he]
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hr i).1) (by linarith),(div_le_one (by linarith)).mpr ?_⟩
  exact (sum_le_sum (s:=Ico 1 m) (fun i _ => (hr i).2)).trans_eq
    (by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hm,Nat.cast_one])

end
end Erdos137.Shift
#print axioms Erdos137.Shift.moments
#print axioms Erdos137.Shift.meanCarry_range
