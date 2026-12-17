import Erdos137.MixedIntegral

namespace Erdos137.Mixed
open Real
noncomputable section

/-- Local data for m = ord_p(N), r = ord_p((N-1)(N+1)). -/
def proximity (p m : ℕ) : ℝ :=
  if 2 ≤ m then if p = 2 ∨ p = 3 then (m:ℝ)-1 else m else 0

def jet (p m r : ℕ) : ℝ :=
  if 2 ≤ m then if p = 3 then (m:ℝ)-3/2 else (m:ℝ)-1
  else if m = 1 then if p = 2 ∨ p = 3 then -(1/2) else 0
  else if p = 2 then -1 else if p = 3 then -max 0 (3/2-(r:ℝ)/2)
  else if r = 1 then -(1/2) else 0

def multiplier (p m : ℕ) : ℝ :=
  if 5 ≤ p ∧ 3 ≤ m then 1/4 else 11/50

def weight (p m : ℕ) := multiplier p m * proximity p m

def score (p m r : ℕ) := net (proximity p m) (jet p m r) (weight p m)

theorem factor_bounds (p m : ℕ) :
    11/50 ≤ multiplier p m ∧ multiplier p m ≤ 1/4 := by
  unfold multiplier
  split <;> norm_num

theorem proximity_nonneg (p m : ℕ) : 0 ≤ proximity p m := by
  unfold proximity
  split
  · rename_i hm
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    split <;> linarith
  · exact le_rfl

theorem weight_bounds (p m : ℕ) :
    11/50 * proximity p m ≤ weight p m ∧ weight p m ≤ 1/4 * proximity p m := by
  obtain ⟨hl,hu⟩ := factor_bounds p m
  exact ⟨mul_le_mul_of_nonneg_right hl (proximity_nonneg p m),
    mul_le_mul_of_nonneg_right hu (proximity_nonneg p m)⟩

theorem weight_lower (p m : ℕ) (hs : 5 ≤ p → m ≠ 1) (hp : p.Prime) :
    11/50 * ((m:ℝ) - (if p = 2 then 1 else 0) - (if p = 3 then 1 else 0))
      ≤ weight p m := by
  refine le_trans ?_ (weight_bounds p m).1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcase : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun he => (show ¬Nat.Prime 4 by decide) (he ▸ hp)
    omega
  unfold proximity
  by_cases hm : 2 ≤ m
  · rw [ite_eq_left hm]
    split_ifs <;> first | omega | linarith
  · rw [ite_eq_right hm]
    have hlt : m < 2 := by omega
    interval_cases m
    · split_ifs <;> norm_num
    · rcases hcase with rfl|rfl|h5
      · norm_num
      · norm_num
      · exact (hs h5 rfl).elim

private theorem active_score (p m r : ℕ) (hm : 2 ≤ m) :
    (if 5 ≤ p ∧ 3 ≤ m then Z else Y) * proximity p m ≤ 100/79 * score p m r := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold score weight multiplier
  split
  · rename_i h
    have hp2 : p ≠ 2 := by omega
    have hp3 : p ≠ 3 := by omega
    have hm3 : (3:ℝ) ≤ m := by exact_mod_cast h.2
    unfold Z
    apply activeNet (proximity_nonneg p m) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num)
    simp only [proximity,jet,hm,hp2,hp3,or_self,ite_true,ite_false]
    linarith
  · unfold Y
    apply activeNet (proximity_nonneg p m) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num)
    unfold proximity jet
    split_ifs <;> first | omega | linarith

private theorem inactive_score (p m r : ℕ) (hm : m < 2) (hd : jet p m r ≤ 0) :
    100/79 * score p m r = 70/79 * jet p m r := by
  simpa only [score,weight,proximity,ite_eq_right (not_le.mpr hm),mul_zero] using inactiveNet hd

set_option maxHeartbeats 600000 in
/-- The two ramified corrections cover the loss of one unit of proximity
at active places and the entire jet loss at inactive places. -/
theorem score_lower (p m r : ℕ) (hp : p.Prime) (hs : 5 ≤ p → m ≠ 1 ∧ r ≠ 1)
    (h3 : p = 3 → m = 0 → 1 ≤ r) :
    Y * m + (Z-Y) * (if 5 ≤ p ∧ 3 ≤ m then (m:ℝ) else 0) -
      (if p = 2 then localCost Y m else 0) - (if p = 3 then localCost Y m else 0)
      ≤ 100/79 * score p m r := by
  have hcase : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun he => (show ¬Nat.Prime 4 by decide) (he ▸ hp)
    omega
  by_cases hm : 2 ≤ m
  · refine le_trans ?_ (active_score p m r hm)
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    unfold proximity localCost
    split_ifs <;> first | omega | linarith
  have hd : jet p m r ≤ 0 := by
    unfold jet
    split_ifs <;> linarith [le_max_left (0:ℝ) (3/2-(r:ℝ)/2)]
  rw [inactive_score p m r (by omega) hd]
  rcases hcase with rfl|rfl|h5
  · interval_cases m <;> norm_num [localCost,jet]
  · interval_cases m
    · have hr : (1:ℝ) ≤ r := by exact_mod_cast h3 rfl rfl
      have hu : max 0 (3/2-(r:ℝ)/2) ≤ 1 := max_le (by norm_num) (by linarith)
      norm_num [localCost,jet]
      linarith
    · norm_num [localCost,jet]
  · obtain ⟨h1,hr⟩ := hs h5
    have hp2 : p ≠ 2 := by omega
    have hp3 : p ≠ 3 := by omega
    have h0 : m = 0 := by omega
    subst m
    norm_num [jet,hp2,hp3,hr]

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.score_lower
