import ShiftBilinExpand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Erdos137.Price
open Real MeasureTheory Set Erdos137.Shift Pair
noncomputable section
variable {p : ℕ} (hp : p.Prime) (X : ℝ)

def sample (p : ℕ) (X : ℝ) (J : JumpTest) (s : ℕ) (t : ℝ) :=
  if (p:ℝ)^s/t ≤ X then J.eval ((p:ℝ)^s/t) else 0

def truncated (p : ℕ) (X : ℝ) (F G : JumpTest) (k : ℕ) :=
  Set.indicator (Iic (X:ℝ)) (down F.eval G.eval (p^k))

include hp in
theorem trunc_int (F G : JumpTest) (k j : ℕ) :
    IntervalIntegrable (truncated p X F G k) volume ((p:ℝ)^j) ((p:ℝ)^(j+1)) := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hi := (down_eval F G (p^k) (pow_pos (zero_lt_one.trans_le h) j)
    (pow_le_pow_right₀ h (Nat.le_succ j))).int
  exact intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Iic)

include hp in
theorem one_strip (F G : JumpTest) (k s : ℕ) :
    Eval (1/(p:ℝ)) 1
      (fun t => sample p X F (s+k) t * sample p X G s t / (p:ℝ)^(s+k))
      (∫ u in (p:ℝ)^(s+k)..(p:ℝ)^(s+k+1), truncated p X F G k u) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 := zero_lt_one.trans_le hp1
  have hl : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ hp0).mpr (by rw [one_mul]; exact hp1)
  let d := (p:ℝ)^(s+k)
  have hd : 0 < d := by unfold d; positivity
  let f := fun t : ℝ => d/t
  let f' := fun t : ℝ => -d/t^2
  have hc : ContinuousOn f (uIcc (1/(p:ℝ)) 1) := by
    rw [uIcc_of_le hl]
    exact continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le (by positivity) ht.1).ne'
  have hder : ∀ t ∈ Ioo (min (1/(p:ℝ)) 1) (max (1/(p:ℝ)) 1), HasDerivAt f (f' t) t := by
    rw [min_eq_left hl,max_eq_right hl]
    intro t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    simpa [f,f'] using! (hasDerivAt_const t d).div (hasDerivAt_id' t) ht0.ne'
  have hs : ∀ t ∈ Ioo (min (1/(p:ℝ)) 1) (max (1/(p:ℝ)) 1), f' t ≤ 0 :=
    fun t _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _)
  have ha : f (1/p) = (p:ℝ)^(s+k+1) := by simp [f,d,pow_succ]
  have hb : f 1 = (p:ℝ)^(s+k) := by simp [f,d]
  let g := truncated p X F G k
  have he : EqOn (fun t => sample p X F (s+k) t * sample p X G s t / (p:ℝ)^(s+k))
      (fun t => -((g ∘ f) t * f' t)) (uIcc (1/(p:ℝ)) 1) := by
    rw [uIcc_of_le hl]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have heq : d/t/(↑(p^k : ℕ) : ℝ) = (p:ℝ)^s/t := by
      rw [Nat.cast_pow,show d = (p:ℝ)^s * (p:ℝ)^k by exact pow_add ..]
      field_simp
    simp only [sample,g,truncated,Set.indicator,mem_Iic,Function.comp_apply,f,f',down,heq]
    by_cases h : d/t ≤ X
    · have ht' : (p:ℝ)^s/t ≤ X :=
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ hp1 (Nat.le_add_right s k)) ht0.le).trans h
      change (if d/t ≤ X then F.eval (d/t) else 0) * _ / d = _
      rw [ite_eq_left h,ite_eq_left ht',ite_eq_left h]
      field_simp
    · change (if d/t ≤ X then F.eval (d/t) else 0) * _ / d = _
      rw [ite_eq_right h,ite_eq_right h]
      simp
  constructor
  · apply (intervalIntegrable_congr (he.mono uIoc_subset_uIcc)).mpr
    apply IntervalIntegrable.neg
    rw [intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hc hder hs,ha,hb]
    exact (trunc_int hp X F G k (s+k)).symm
  · rw [intervalIntegral.integral_congr he,intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hc hder hs,ha,hb,
      ← intervalIntegral.integral_symm]

include hp in
theorem strips (F G : JumpTest) (hX : 1 ≤ X) (hz : ∀ u, 0 < u → u < 1 → G.eval u = 0)
    {k D : ℕ} (hk : k ≤ D) (hD : X < (p:ℝ)^(D+1)) :
    Eval (1/(p:ℝ)) 1
      (fun t => ∑ s ∈ Finset.range (D+1-k),
        sample p X F (s+k) t * sample p X G s t / (p:ℝ)^(s+k))
      (contact 1 X F.eval G.eval (p^k)) := by
  let d := down F.eval G.eval (p^k)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 := zero_lt_one.trans_le hp1
  have hpK : (1:ℝ) ≤ (p:ℝ)^k := one_le_pow₀ hp1
  have hpD : (X:ℝ) < (p:ℝ)^(D+1) := by exact_mod_cast hD
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hi := Eval.sum (Finset.range (D+1-k)) (fun s _ => one_strip hp X F G k s)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=fun s => (p:ℝ)^(s+k))
    (n:=D+1-k) (fun s _ => by
      rw [show s+1+k = s+k+1 by omega]
      exact trunc_int hp X F G k (s+k))
  simp only [show ∀ s : ℕ, s+1+k = s+k+1 from fun s => by omega,Nat.zero_add,
    Nat.sub_add_cancel (show k ≤ D+1 by omega)] at hs
  refine ⟨hi.int,hi.val.trans (hs.trans ?_)⟩
  have hi' (x : ℝ) (hx' : 1 ≤ x) : IntervalIntegrable (truncated p X F G k) volume 1 x :=
    intervalIntegrable_iff.mpr ((down_eval F G (p^k) zero_lt_one hx').int.def'.indicator measurableSet_Iic)
  have he : (∫ t in (1:ℝ)..(p:ℝ)^k, truncated p X F G k t) = 0 := by
    trans ∫ _ in (1:ℝ)..(p:ℝ)^k, (0:ℝ)
    swap
    · simp
    apply intervalIntegral.integral_congr_uIoo
    intro t ht'
    rw [uIoo_of_le hpK] at ht'
    have ht0 := zero_lt_one.trans ht'.1
    have hg := hz (t/(p:ℝ)^k) (by positivity)
      ((div_lt_one (by positivity : 0 < (p:ℝ)^k)).mpr ht'.2)
    simp [truncated,indicator,down,hg]
  have hh := (hi' _ hpK).symm.trans (hi' _ (hx.trans hpD.le))
  rw [← zero_add (∫ t in (p:ℝ)^k..(p:ℝ)^(D+1), truncated p X F G k t),← he,
    intervalIntegral.integral_add_adjacent_intervals (hi' _ hpK) hh]
  exact intervalIntegral.integral_indicator (f:=d) ⟨hx,hpD.le⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.strips
