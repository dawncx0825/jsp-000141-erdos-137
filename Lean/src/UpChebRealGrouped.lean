import UpChebRealCircles
import UpChebRealPeriod
import UpChebRealAllocation
import UpChebRealCoverage

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section

theorem offer_small (L : ℝ) (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, L * (log G)^n ≤ G := by
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp go).const_mul L
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with G h hg
  change L*((log G)^n*exp (-log G)) < 1 at h
  rw [exp_neg,exp_log (by positivity : 0 < (G:ℝ)),← mul_assoc,← div_eq_mul_inv,
    div_lt_one (by positivity)] at h
  exact h.le

theorem star_room (G N : ℕ) (hG : 4 ≤ (G:ℝ)) (hN : N ≤ G^4)
    {W : ℝ} (hw : 0 ≤ W) (hW : 2*W ≤ G) :
    (N:ℝ)*2*(W+2) ≤ (G:ℝ)^6 := by
  have hN' : (N:ℝ) ≤ (G:ℝ)^4 := by exact_mod_cast hN
  have hl : 2*(W+2) ≤ (G:ℝ)^2 := by nlinarith
  rw [mul_assoc]
  exact (mul_le_mul hN' hl (by positivity) (by positivity)).trans_eq (by ring)

variable {k : ℕ}
def ordinary (p : Option (Fin k) → Nat.Primes) (i : Fin k) := log (p (some i)).val

set_option maxHeartbeats 500000 in
theorem grouped (K : Type) [Field K] [NumberField K] (k e : ℕ) (M : ℝ)
    (he : 0 < e) (hM : 0 ≤ M) :
    ∃ (C C' : ℝ) (D b : ℕ), 0 < C ∧ 0 < C' ∧ 0 < D ∧
      ∀ᶠ G : ℕ in atTop, ∀ p₀ : Nat.Primes,
        ∃ p : Option (Fin (k+1)) → Nat.Primes,
          (∀ i, p i ≠ p₀ ∧ Eligible K C (p i) ∧
            periodTarget G i < log (p i).val ∧ log (p i).val < periodTarget G i + 1) ∧
          CanPlace univ p ((eps G)^2) (exp ((b:ℝ)*(log G)^2)) ∧
          (∀ B : Fin (k+1) → ℝ, (∀ i, 0 ≤ B i ∧ B i ≤ M) →
            Nonempty (Allocation K C' D G e p₀ (ordinary p) B)) ∧
          ∀ (N : ℕ) (W : ℝ), N ≤ G^4 → 0 ≤ W → 2*W ≤ G →
          ∀ x : ℕ → Fin (k+1) → ℝ, ∃ t : ℕ → ℝ,
            (∀ j : ℕ, (j+1:ℝ)*(4*G) ≤ t j ∧
              t j ≤ (j+1:ℝ)*(4*G + exp ((b:ℝ)*(log G)^2))) ∧
            (∀ j l : ℕ, j < l → t j + ((l:ℝ)-j)*(4*G) ≤ t l) ∧
            (∀ j i, Hits (ordinary p i) (eps G/10) (t j-x j i)) ∧
            (∀ i < N, ∀ j < N, ∀ z y : ℝ, |z-t i| ≤ W → |y-t j| ≤ W →
              ∀ m : ℤ, z-y=m*log (p none).val → i = j ∧ m = 0) ∧
            (∀ i j : ℕ, i < j → ∀ z y : ℝ, |z-t i| ≤ W → |y-t j| ≤ W → z + 3*G ≤ y) := by
  obtain ⟨C,b,hC,hp⟩ := periods K (k+1)
  obtain ⟨C',D,hC',hD,ha⟩ := allocate K k e M he hM
  refine ⟨C,C',D,b,hC,hC',hD,?_⟩
  filter_upwards [hp,ha,eventually_ge_atTop (4:ℕ),eps_zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num))] with G hP hA hg hε p₀
  obtain ⟨p,hp,h⟩ := hP p₀
  refine ⟨p,hp,h,?_,?_⟩
  · exact fun B hB => hA p₀ _ _ (fun i => (hp (some i)).2.2) hB
  intro N W hN hw hW x
  change eps G < 1/10 at hε
  have hδ : (eps G)^2 ≤ eps G/10 := by nlinarith [eps_pos G]
  have hroom : (N:ℝ)*2*(W+2) ≤ log (p none).val :=
    (star_room G N (by exact_mod_cast hg) hN hw hW).trans (hp none).2.2.1.le
  obtain ⟨t,ht,hd,hs,hsep⟩ := assign_slots (d:=4*G) h (by linarith) hw hroom x
  refine ⟨t,ht,hd,?_,hsep,?_⟩
  · intro j i
    obtain ⟨m,hm⟩ := hs j i
    exact ⟨m,hm.trans hδ⟩
  intro i j hij z y hz hy
  have hj : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  linarith [hd i j hij,(abs_le.mp hz).2,(abs_le.mp hy).1,
    mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α:=ℝ) G)]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.grouped
