import UpChebRealDyadic
namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real
open scoped Classical Topology
noncomputable section

theorem many_lower {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, (n:ℝ) ≤ u →
      (4 * 2^n) * (u+1) ≤ c * exp u := by
  have he : 1 < exp 1 / 2 := by
    rw [one_lt_div (by norm_num : (0:ℝ) < 2)]
    linarith [add_one_lt_exp one_ne_zero]
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 he
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (gt_mem_nhds (show 0 < c / 8 by positivity))]
    with n hn h u hu
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  change (n:ℝ)^1 / (exp 1 / 2)^n < c/8 at h
  rw [pow_one,div_pow,← exp_nat_mul,mul_one,div_div_eq_mul_div] at h
  have hl : 4 * (2:ℝ)^n * (n+1) ≤ c * exp n := by
    rw [div_lt_iff₀ (exp_pos _)] at h
    linarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (2:ℝ)^n by positivity)]
  have hm : u+1 ≤ (n+1) * exp (u-n) := by
    have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (u-n))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith
  calc
    _ ≤ 4 * 2^n * ((n+1) * exp (u-n)) := by gcongr
    _ ≤ c * exp u := by
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hl (exp_pos (u-n)).le).trans_eq ?_
      rw [mul_assoc,← exp_add,add_sub_cancel]

def Pool (K : Type) [Field K] [NumberField K] (C : ℝ) (u : ℝ)
    (p₀ : Nat.Primes) (S : Finset Nat.Primes) : Prop :=
  ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2 ∧ p ≠ p₀ ∧ Eligible K C p

theorem many_windows (K : Type) [Field K] [NumberField K] :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, (n:ℝ) ≤ u → ∀ p₀ : Nat.Primes, ∃ S : Finset Nat.Primes,
      Pool K C u p₀ S ∧ 2*2^n ≤ S.card ∧ 8*exp u ≤ (D:ℝ)*u*S.card := by
  obtain ⟨c,C,hc,hC,hs⟩ := many_eligible K
  obtain ⟨D,hD⟩ := exists_nat_gt (32/c)
  have hd : 0 < (D:ℝ) := lt_trans (by positivity) hD
  refine ⟨C,D,hC,by exact_mod_cast hd,?_⟩
  obtain ⟨U,hU⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop (1:ℕ),many_lower hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)] with n hn hh hnU u hu p₀
  have hu' : 1 ≤ u := le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) hu
  obtain ⟨S,hc',hS⟩ := hU u (hnU.trans hu)
  have hk : 4 * 2^n ≤ S.card := by
    have := le_of_mul_le_mul_right ((hh u hu).trans hc') (by linarith : 0 < u+1)
    exact_mod_cast this
  let T := S.erase p₀
  have hT : S.card ≤ T.card + 1 := by
    unfold T
    by_cases h : p₀ ∈ S
    · exact (card_erase_add_one h).ge
    · simp [erase_eq_of_notMem h]
  have h1 : 0 < 2^n := by positivity
  refine ⟨T,?_,by omega,?_⟩
  · intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    exact ⟨(hS p hp).1,(hS p hp).2.1,hne,(hS p hp).2.2⟩
  have hs' : (S.card:ℝ) ≤ 2 * T.card := by exact_mod_cast (by omega : S.card ≤ 2*T.card)
  have hbound : c * exp u ≤ 4 * (T.card:ℝ) * u := by
    refine hc'.trans ?_
    have hh' := mul_le_mul hs' (show u+1 ≤ 2*u by linarith)
      (by linarith) (by positivity)
    linarith
  rw [div_lt_iff₀ hc] at hD
  linarith [mul_le_mul_of_nonneg_left hbound hd.le,
    mul_le_mul_of_nonneg_right hD.le (exp_pos u).le]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.many_windows
