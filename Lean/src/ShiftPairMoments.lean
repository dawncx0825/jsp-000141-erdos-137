import ShiftPairCarry

namespace Erdos137.Shift.Pair
open Real MeasureTheory Finset
noncomputable section
variable {M : ℕ} {a A B X : ℝ}

theorem family_moments (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) :
    logSum a X M (fun j => (family hM c hb hA j).eval) = (M-1:ℝ)*logMoment M A B X ∧
    rankSum a X M (fun j => (family hM c hb hA j).eval) = (M-1:ℝ)*rankMoment M A B X := by
  let J := family hM c hb hA
  have hg := moments (by exact_mod_cast hM.pos : (1:ℝ) ≤ M) hb hA ha hx hs
  have hf (u : ℝ) (hu : u ∈ Set.uIcc a X) :
      (∑ j ∈ tags M, (J j).eval u) = (M-1:ℝ)*meanCarry M A B u := by
    rw [Set.uIcc_of_le hx] at hu
    exact sum_family hM c hb hA (ha.le.trans hu.1)
  constructor
  · have he := Eval.sum (tags M) (fun j _ => eval_first (J j) ha hx)
    rw [logSum,← he.val,← hg.2.2.1,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [← sum_div,hf _ hu,mul_div_assoc]
  · have he := Eval.sum (tags M) (fun j _ => eval_second (J j) ha hx)
    rw [rankSum,← he.val,← hg.2.2.2,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [← sum_div,hf _ hu,mul_div_assoc]

theorem card_tags (hM : M.Prime) : ((tags M).card:ℝ) = M-1 := by
  rw [tags_prime hM,Nat.card_Ico,Nat.cast_sub hM.pos,Nat.cast_one]

theorem family_correction (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) (w : ℕ → ℝ → ℝ) :
    (rankSum a X M (fun j => (family hM c hb hA j).eval) * logSum a X M w +
      logSum a X M (fun j => (family hM c hb hA j).eval) * rankSum a X M w) /
        (tags M).card = rankMoment M A B X * logSum a X M w +
      logMoment M A B X * rankSum a X M w := by
  obtain ⟨hl,hr⟩ := family_moments hM c hb hA ha hx hs
  have hm : (1:ℝ) < M := by exact_mod_cast hM.one_lt
  rw [card_tags hM,hl,hr]
  rw [div_eq_iff (sub_pos.mpr hm).ne']
  ring

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.family_correction
