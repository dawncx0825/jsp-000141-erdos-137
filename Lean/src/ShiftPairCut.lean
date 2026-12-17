import ShiftPairMatrix

namespace Erdos137.Shift.Pair
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M i j : ℕ} {A B a X u : ℝ}

def nset (a X : ℝ) := Ioc 0 ⌊X/a⌋₊

def lowSum (a X : ℝ) (M : ℕ) (f : ℕ → ℝ → ℝ) (j : ℕ) (u : ℝ) :=
  ∑ n ∈ nset a X, Λ n * low M f j n u

def highSum (a X : ℝ) (M : ℕ) (f : ℕ → ℝ → ℝ) (i : ℕ) (u : ℝ) :=
  ∑ n ∈ nset a X, if n*u ≤ X then Λ n/n * high M f i n u else 0

theorem lowSum_cut (ha : 0 < a) (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A)
    (hu : 0 < u) (hx : u ≤ X) (j : ℕ) :
    lowSum a X M (profile M A B) j u =
      ∑ n ∈ Ioc 0 ⌊M*(A*u)⌋₊, Λ n * low M (profile M A B) j n u := by
  have hp := hb.trans hA
  have ht : M*(A*u) ≤ X/a := by
    rw [le_div_iff₀ ha,show M*(A*u)*a = M*A*a*u by ring]
    exact (mul_le_of_le_one_left hu.le hs).trans hx
  symm
  refine sum_subset (Ioc_subset_Ioc (le_refl _) (Nat.floor_mono ht)) ?_
  intro n hn hn'
  have hn1 := (mem_Ioc.mp hn).1
  have hn2 : (0:ℝ) < n := by exact_mod_cast hn1
  have ht' : M*A*(u/n) < 1 := by
    rw [← mul_div_assoc,div_lt_one hn2,mul_assoc]
    exact lt_of_not_ge fun h => hn' (mem_Ioc.mpr ⟨hn1,Nat.le_floor h⟩)
  refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi => ?_)
  rw [profile_zero hi hb hA (by positivity) ht',mul_zero]

theorem highSum_cut (ha : 0 < a) (hu : a ≤ u) (hx : u ≤ X) (M i : ℕ) (f : ℕ → ℝ → ℝ) :
    highSum a X M f i u = ∑ n ∈ Ioc 0 ⌊X/u⌋₊, Λ n/n * high M f i n u := by
  have hp := ha.trans_le hu
  have ht := hp.trans_le hx
  have he : (nset a X).filter (fun n : ℕ => n*u ≤ X) = Ioc 0 ⌊X/u⌋₊ := by
    ext n
    rw [nset,mem_filter,mem_Ioc,mem_Ioc,← le_div_iff₀ hp,
      ← Nat.le_floor_iff (div_nonneg ht.le hp.le)]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,h.2.trans (Nat.floor_mono (div_le_div_of_nonneg_left ht.le ha hu))⟩,h.2⟩⟩
  rw [highSum,← sum_filter,he]

def action (a X : ℝ) (M : ℕ) (f : ℕ → ℝ → ℝ) (j : ℕ) (u : ℝ) :=
  same M f j u - lowSum a X M f j u - highSum a X M f j u

theorem slot_action (hM : M=1 ∨ M.Prime) (j : ↥(tags M)) (ha : 0 < a) (hs : M*A*a ≤ 1)
    (hb : 0 < B) (hA : B < A) (hu : a ≤ u) (hx : u ≤ X) :
    (slot hM j).finite A B X u = action a X M (profile M A B) j.val u := by
  have hp := ha.trans_le hu
  rw [action,lowSum_cut ha hs hb hA hp hx,highSum_cut ha hu hx]
  have he := valid hM j.property
  generalize hj : j.val = i at he
  unfold Slot.finite
  dsimp only [slot]
  rw [hj]
  rcases he with ⟨h,k⟩|⟨h,k⟩
  · simp only [h,k,ite_true,same,diagonal,tags_one,sum_singleton,Nat.cast_one,log_one,
      zero_mul,zero_sub,one_mul,low,high,link,profile_one,ordinaryLower_sum hb hA hp,ordinaryUpper]
  · have hi : i ∈ tags M := hj ▸ j.property
    have hl := (mem_Ico.mp hi).1
    erw [ite_eq_right h.ne_one,same_profile h hi,lowerRow_sum h hl k hb hA hp,upper]
    simp_rw [low_profile h,high_profile h hi]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.slot_action
