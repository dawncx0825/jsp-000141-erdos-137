import JSP300.Directions
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra

namespace Erdos364.Directions
open Finset Polynomial IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ζ z t : K}

omit [IsUltrametricDist K] in
lemma unit_norm {n : ℕ} (hn : n ≠ 0) (ht : t^n = 1) : ‖t‖ = 1 := by
  have h : ‖t‖^n = (1:ℝ)^n := by rw [← norm_pow,ht,norm_one,one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp h

/-- The closest root gives the full derivative bound even in residue
characteristics 2 and 3. This only addresses distance, not ramification. -/
theorem closest (hζ : IsPrimitiveRoot ζ 12) (z : K) :
    ∃ t : K, t^12 = 1 ∧ ‖z-t‖*‖(12:K)‖ ≤ ‖z^12-1‖ := by
  obtain ⟨i,_,hi⟩ := (range 12).exists_min_image (fun i => ‖z-ζ^i‖)
    (nonempty_range_iff.mpr (by decide))
  let t := ζ^i
  have ht : t^12 = 1 := by
    unfold t
    rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  refine ⟨t,ht,?_⟩
  have ht1 := unit_norm (by decide) ht
  have lower (k : ℕ) : ‖1-ζ^(k+1)‖ ≤ ‖z-ζ^(k+1)*t‖ := by
    let w := ζ^(k+1)*t
    have hw : w^12 = 1 := by
      unfold w
      rw [mul_pow,ht,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,one_mul]
    obtain ⟨j,hj,hj'⟩ := hζ.eq_pow_of_pow_eq_one hw
    have hnear : ‖z-t‖ ≤ ‖z-w‖ := by rw [← hj']; exact hi j (mem_range.mpr hj)
    calc
      _ = ‖t-w‖ := by
        rw [show t-w=(1-ζ^(k+1))*t by unfold w; ring,norm_mul,ht1,mul_one]
      _ = ‖-(z-t)+(z-w)‖ := by congr 1; ring
      _ ≤ max ‖-(z-t)‖ ‖z-w‖ := norm_add_le_max _ _
      _ = ‖z-w‖ := by rw [norm_neg,max_eq_right hnear]
  have hprod : z^12-1 = ∏ k ∈ range 12, (z-ζ^k*t) := by
    have h := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hζ (by decide) ht)
    simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_C] using h
  have hs : (∏ k ∈ range 11, (1-ζ^(k+1))) = (12:K) := by
    have h := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 11) hζ
    norm_num at h
    exact h
  rw [hprod,show 12=11+1 by rfl,prod_range_succ',pow_zero,one_mul,
    norm_mul,mul_comm,← hs,norm_prod,norm_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (s := range 11) (fun _ _ => norm_nonneg _)
    (fun k _ => lower k)) (norm_nonneg (z-t))

/-- In the step-one cover the factor 2 cancels. In additive valuation
notation the resulting bound reads V(z−t) ≥ V(N)−V(6). -/
theorem active_distance [CharZero K] (hζ : IsPrimitiveRoot ζ 12)
    {I N : K} (hI : I^2 = -1) (hz : ‖z‖ = 1)
    (he : z^12-1 = 2*I*N*z^6) :
    ∃ t : K, t^12 = 1 ∧ ‖z-t‖*‖(6:K)‖ ≤ ‖N‖ := by
  obtain ⟨t,ht,h⟩ := closest hζ z
  have hI' : ‖I‖ = 1 := unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)
  refine ⟨t,ht,?_⟩
  rw [he,show (12:K)=2*6 by norm_num] at h
  simp only [norm_mul,norm_pow,hI',hz,one_pow,mul_one] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (by norm_num : (2:K) ≠ 0))
  rwa [← mul_assoc,mul_comm ‖(2:K)‖,mul_assoc]

theorem cover_unit {u : K} (hu : ‖u‖ ≤ 1)
    (he : z^12-1 = u*z^6) : ‖z‖ = 1 := by
  have h : ‖u*z^6‖ ≤ ‖z‖^6 := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) hu
  have h1 : ‖z‖^12 ≤ max (‖z‖^6) 1 := by
    rw [← norm_pow,sub_eq_iff_eq_add.mp he]
    exact (norm_add_le_max _ _).trans (max_le_max h norm_one.le)
  have h2 : 1 ≤ max (‖z‖^12) (‖z‖^6) := by
    calc
      _ = ‖z^12 + -(u*z^6)‖ := by rw [← he,show z^12 + -(z^12-1) = 1 by ring,norm_one]
      _ ≤ _ := (norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le (by rwa [norm_neg]))
  rw [show 12=6*2 by rfl,pow_mul] at h1 h2
  have h3 : ‖z‖^6 = 1 := by
    have hp : 0 ≤ ‖z‖^6 := by positivity
    rcases le_total (‖z‖^6) 1 with hle|hle
    · rw [max_eq_right (by nlinarith)] at h2
      exact le_antisymm hle h2
    · rw [max_eq_left hle] at h1
      nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp (by simpa using h3)

end Erdos364.Directions
