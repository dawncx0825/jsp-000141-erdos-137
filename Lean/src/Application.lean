import Erdos137.FiniteDone
import Erdos137.SquareTable
import Erdos137.HeightCoeffs
import Erdos137.ClassSplitPlans
import Erdos137.AnchorTable
import Erdos137.AnchorGrid
import Erdos137.Radius
import Erdos137.RadiusData
import Erdos137.StrideTable
import Erdos137.LastTwo
import Erdos137.BitTable
import Erdos137.Teen
import Erdos137.SmallPoint
import Erdos137.SmallReal
import Erdos137.SmallTable
import Erdos137.SmallMargin
import Erdos137.MidGain
import Erdos137.MidReal
import Erdos137.MidTable
import Erdos137.BetterMass
import Erdos137.BetterReal
import Erdos137.BetterCost
import Erdos137.BetterGain
import Erdos137.Square
import Erdos137.Geometry
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import OAI.NumberTheory.Beal.SpectralBound.Inequality

open OAI.NumberTheory.Beal NumberField

namespace Erdos137.Beal

/-- The proved upstream spectral inequality applied to the consecutive
block construction. BlockData includes the explicit stability margin. -/
theorem blockComparison (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] (B : BlockData) (n : ℤ) (hn : n ≠ 0)
    {d : ℕ} (pad : Fin d → Fin 2 → ℤ) :
    (blockInput K B n hn pad).Bound :=
  Spectral.inequality (blockInput K B n hn pad)

theorem primeComparison (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] (B : BlockData) (n : ℕ) (hn : (n:ℤ) ≠ 0)
    {d : ℕ} (pad : Fin d → Fin 2 → ℤ) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (hb : B.b = band q hq hu) :
    let s := blockInput K B n hn pad
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, contribution B s q p) ≤
      B.b.width * (s.j - 2*Real.log n + 2*B.b.len + 4*Spectral.theta B.b) :=
  stripComparison B n hn pad q hq hu hb (blockComparison K B n hn pad)

#print axioms blockComparison
#print axioms primeComparison

/-- The one-band comparison over Q(i), with the number-field sums,
matrix entries, jet hypotheses and scale eliminated. -/
theorem scalarComparison (B : BlockData) (hm : 1 ≤ B.m) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (hb : B.b = band q hq hu) :
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, localBenefit B q p) ≤
      (1-q)*(2*Real.log (B.a+B.m : ℕ) - Real.log ((B.m:ℝ)/4) - 2*Real.log q) +
        2*(-(1-q)*(Real.eulerMascheroniConstant+Real.log (2*Real.pi)) -
          q*Real.log q - (1-q)*Real.log (1-q)) := by
  let K := CyclotomicField 4 ℚ
  have hcycl : IsCyclotomicExtension {4} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have : IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by decide)
  exact scalarOfBound K B hm q hq hu hb (Spectral.inequality (padded K B hm))

#print axioms scalarComparison
end Erdos137.Beal

namespace Erdos137.Beal
open Real
/-- A direct application for all sufficiently long blocks beyond the square range. -/
theorem farLong (a m : ℕ) (ha : 1 ≤ a) (hk : 128 ≤ m+1)
    (hbig : 2^18 < a) (hx : (m+1)^2 < a+m) : HasSimple (block a (m+1)) := by
  apply (simple_iff _).mpr
  intro h
  have hm : (127:ℝ) ≤ m := by exact_mod_cast (by omega : 127 ≤ m)
  have hk' : (128:ℝ) ≤ (m+1 : ℕ) := by exact_mod_cast hk
  have hkp : 0 < ((m+1 : ℕ) : ℝ) := by linarith
  have hL : 12.47 ≤ log (a+m : ℕ) := by
    have ht := log_le_log (show (0:ℝ) < 2^18 by norm_num)
      (show (2:ℝ)^18 ≤ (a+m : ℕ) by exact_mod_cast (by omega : 2^18 ≤ a+m))
    rw [log_pow] at ht
    norm_num at ht ⊢
    linarith [log_two_gt_d9]
  have hH : 2*log (m+1 : ℕ) ≤ log (a+m : ℕ) := by
    have ht := log_le_log (pow_pos hkp 2)
      (show ((m+1 : ℕ):ℝ)^2 ≤ (a+m : ℕ) by exact_mod_cast hx.le)
    rw [log_pow, Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨q,hq,hu,he⟩ := betterParam m hm
  have he' : q*q*(((m+1 : ℕ):ℝ)-1) = 1/36 := by simpa using he
  obtain ⟨hstab,hgap⟩ := betterReal hk' hL hH hq hu he' (betterMass a m ha hk hx)
  obtain ⟨j,hj⟩ := existsPeaks a m
  let B : BlockData := {
    a := a, m := m, ha := ha, power := h, j := j, peak := hj,
    u := fun _ => 2*q, hu := fun _ => by positivity,
    l := 2*q, r := 2*q, hl := by positivity,
    bounds := fun _ _ => ⟨le_rfl,le_rfl⟩,
    b := band q hq (by linarith), margin := by rw [width]; linarith }
  have hcomp := scalarComparison B (by change 1 ≤ m; omega) q hq (by linarith) rfl
  have hc := betterCost36 (log (a+m : ℕ)) m q (by linarith) (by linarith) hq hu he
  have ht : 2 * log (a+m : ℕ) + 5 - 4 <
      ∑ p ∈ (block a (m+1)).primeFactors, localBenefit B q p := by
    refine hgap.trans_le ?_
    have hl := mul_le_mul_of_nonneg_left (logActive a m ha h j hj)
      (show (0:ℝ) ≤ 2*q by positivity)
    rw [Finset.mul_sum] at hl
    refine hl.trans (Finset.sum_le_sum ?_)
    intro p hp
    have hi := (hj p).1
    have hi' : (j p : ℝ) ≤ m := by exact_mod_cast hi
    have hg := betterGain m ((m:ℝ)-j p) q (by linarith) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) (j p)]) hq (by linarith) he
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hg (primeMass_nonneg a j p (Nat.mem_primeFactors.mp hp).1)
  exact (not_lt_of_ge (hcomp.trans hc)) ht

theorem arbitraryStartLong (a k : ℕ) (ha : 1 ≤ a) (hk : 128 ≤ k) :
    HasSimple (block a k) := by
  by_cases hsmall : a ≤ 2^18
  · exact boundedStart a k ha hsmall (by omega)
  by_cases hs : a+k-1 ≤ k^2
  · exact belowSquare a k ha (by omega) hs
  obtain _ | m := k
  · omega
  exact farLong a m ha hk (by omega) (by omega)

theorem longIoc : ¬ ∃ k : ℕ, 128 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (arbitraryStartLong (n+1) k (by omega) hk) hn

theorem remainingRegion (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    k ≤ 127 ∧ 2^18 ≤ n ∧ k^2 < n+k := by
  refine ⟨?_,counterexampleRegion n k hk h⟩
  by_contra! hbig
  exact longIoc ⟨k,hbig,n,h⟩

#print axioms remainingRegion
#print axioms farLong
#print axioms arbitraryStartLong
#print axioms longIoc
end Erdos137.Beal

namespace Erdos137.Beal
open Real

theorem midFar (a m : ℕ) (ha : 1 ≤ a) (hm : 34 ≤ m) (hm' : m ≤ 126)
    (hbig : 2^18 < a) (hx : (m+1)^2 < a+m) : HasSimple (block a (m+1)) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨d,e,w,hv⟩ := midTable m hm hm'
  let H := log (a+m : ℕ)
  let q := 1/(4*(d:ℝ))
  have hp : 0 < (m:ℝ) := by positivity
  have hd : (6:ℝ) ≤ d := by exact_mod_cast hv.1
  have hd' : 0 < (d:ℝ) := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hu : q ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : 12.47 ≤ H := by
    have ht := log_le_log (show (0:ℝ) < 2^18 by norm_num)
      (show (2:ℝ)^18 ≤ (a+m : ℕ) by exact_mod_cast (by omega : 2^18 ≤ a+m))
    rw [log_pow] at ht
    unfold H
    norm_num at ht ⊢
    linarith [log_two_gt_d9]
  have hM := midLoss a m d e w ha hx hv
  obtain ⟨hs,hg⟩ := midEstimates m d e w hm hv H q hH rfl
  obtain ⟨j,hj⟩ := existsPeaks a m
  let B : BlockData := {
    a := a, m := m, ha := ha, power := h, j := j, peak := hj,
    u := fun _ => 2*q, hu := fun _ => by positivity,
    l := 2*q, r := 2*q, hl := by positivity,
    bounds := fun _ _ => ⟨le_rfl,le_rfl⟩,
    b := band q hq (by linarith), margin := by
      rw [width]
      unfold H at hs
      linarith only [hs,mul_le_mul_of_nonneg_left hM hq.le] }
  have hcomp := scalarComparison B (by change 1 ≤ m; omega) q hq (by linarith) rfl
  have hc := midCost H m d q hp hd' hq hu rfl
  have hp' : 0 ≤ q*(2.82+((d:ℝ)^2/m-1)) := by
    apply mul_nonneg hq.le
    linarith [show 0 ≤ (d:ℝ)^2/m by positivity]
  have hw := weightedMass a m ha j (fun p => (hj p).1) (midBenefit m q)
    _ H (1+0.694*w) hp' (fun i _ => midUpper m i d q hp hd' hq hu rfl) rfl
    (hM.trans (logActive a m ha h j hj))
  have hl := midLower m d e w hm hv q hq hu rfl
  have he := hg.trans_le ((sub_le_sub (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ H))
    le_rfl).trans hw)
  exact (not_lt_of_ge (hcomp.trans hc)) he

theorem from35 (a k : ℕ) (ha : 1 ≤ a) (hk : 35 ≤ k) :
    HasSimple (block a k) := by
  by_cases hlong : 128 ≤ k
  · exact arbitraryStartLong a k ha hlong
  by_cases hsmall : a ≤ 2^18
  · exact boundedStart a k ha hsmall (by omega)
  by_cases hs : a+k-1 ≤ k^2
  · exact belowSquare a k ha (by omega) hs
  obtain _ | m := k
  · omega
  exact midFar a m ha (by omega) (by omega) (by omega) (by omega)

theorem from35Ioc : ¬ ∃ k : ℕ, 35 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (from35 (n+1) k (by omega) hk) hn

theorem remaining34 (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    k ≤ 34 ∧ 2^18 ≤ n ∧ k^2 < n+k := by
  refine ⟨?_,counterexampleRegion n k hk h⟩
  by_contra! hbig
  exact from35Ioc ⟨k,hbig,n,h⟩

#print axioms midFar
#print axioms from35
#print axioms from35Ioc
#print axioms remaining34
end Erdos137.Beal

namespace Erdos137.Beal
open Real Finset

theorem smallFar (a m : ℕ) (ha : 1 ≤ a) (hl : 16 ≤ m) (hu : m ≤ 33)
    (hbig : 2^18 < a) (hx : (m+1)^2 < a+m) : HasSimple (block a (m+1)) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨u,v,D,hv⟩ := smallTable m hl hu
  obtain ⟨j,hj⟩ := existsPeaks a m
  have hq : (0:ℝ) < 2/25 := by norm_num
  have hq' : (2:ℝ)/25 < 1 := by norm_num
  let B : BlockData := {
    a := a, m := m, ha := ha, power := h, j := j, peak := hj,
    u := fun i => (u i : ℝ)/1000000, hu := fun _ => by positivity,
    l := 0.07, r := 0.18, hl := by norm_num,
    bounds := by
      intro i hi
      have h1 : (70000:ℝ) ≤ u i := by exact_mod_cast (readPoint hv i hi).1
      have h2 : (u i:ℝ) ≤ 180000 := by exact_mod_cast (readPoint hv i hi).2.1
      constructor <;> linarith,
    b := band (2/25) hq hq', margin := by
      rw [width]
      linarith only [smallMargin a m hbig hl hu hx] }
  have hc := scalarComparison B (by change 1 ≤ m; omega) _ hq hq' rfl
  have hg := globalLoss a m ha h j hj _ _ (fun i _ => by positivity) (readLoss hv hu)
  have ht := (smallStrict a m hbig hl hu u v D hv).trans_le hg
  apply (not_lt_of_ge hc)
  refine ht.trans_le (sum_le_sum ?_)
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (smallPoint m (j p) (u (j p)) (v (j p)) (by omega) (hj p).1 (readPoint hv _ (hj p).1).2.2)
    (primeMass_nonneg a j p (Nat.mem_primeFactors.mp hp).1)

theorem from17 (a k : ℕ) (ha : 1 ≤ a) (hk : 17 ≤ k) :
    HasSimple (block a k) := by
  by_cases hlong : 35 ≤ k
  · exact from35 a k ha hlong
  by_cases hsmall : a ≤ 2^18
  · exact boundedStart a k ha hsmall (by omega)
  by_cases hs : a+k-1 ≤ k^2
  · exact belowSquare a k ha (by omega) hs
  obtain _ | m := k
  · omega
  exact smallFar a m ha (by omega) (by omega) (by omega) (by omega)

theorem from17Ioc : ¬ ∃ k : ℕ, 17 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (from17 (n+1) k (by omega) hk) hn

theorem remaining16 (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    k ≤ 16 ∧ 2^18 ≤ n ∧ k^2 < n+k := by
  refine ⟨?_,counterexampleRegion n k hk h⟩
  by_contra! hbig
  exact from17Ioc ⟨k,hbig,n,h⟩

#print axioms smallFar
#print axioms from17
#print axioms from17Ioc
#print axioms remaining16
end Erdos137.Beal

namespace Erdos137.Beal
open Real Finset

theorem teenFar (a m : ℕ) (ha : 1 ≤ a) (hl : 14 ≤ m) (hu : m ≤ 15)
    (hbig : 2^26 < a) (hx : (m+1)^2 < a+m) : HasSimple (block a (m+1)) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨u,v,D,hv,hd,ht0⟩ := teenData m (by omega)
  obtain ⟨j,hj⟩ := existsPeaks a m
  have hq : (0:ℝ) < 2/25 := by norm_num
  have hq' : (2:ℝ)/25 < 1 := by norm_num
  let B : BlockData := {
    a := a, m := m, ha := ha, power := h, j := j, peak := hj,
    u := fun i => (u i : ℝ)/1000000, hu := fun _ => by positivity,
    l := 0.07, r := 0.18, hl := by norm_num,
    bounds := by
      intro i hi
      have h1 : (70000:ℝ) ≤ u i := by exact_mod_cast (hv i hi).1
      have h2 : (u i:ℝ) ≤ 180000 := by exact_mod_cast (hv i hi).2.1
      constructor <;> linarith,
    b := band (2/25) hq hq', margin := by
      rw [width]
      linarith only [teenMargin a m hbig hl hu hx] }
  have hc := scalarComparison B (by change 1 ≤ m; omega) _ hq hq' rfl
  have hg := globalLoss a m ha h j hj _ _ (fun i _ => by positivity) hd
  have ht := (ht0 a hbig).trans_le hg
  apply (not_lt_of_ge hc)
  refine ht.trans_le (sum_le_sum ?_)
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (smallPoint m (j p) (u (j p)) (v (j p)) (by omega) (hj p).1 (hv _ (hj p).1).2.2)
    (primeMass_nonneg a j p (Nat.mem_primeFactors.mp hp).1)

theorem from15 (a k : ℕ) (ha : 1 ≤ a) (hk : 15 ≤ k) :
    HasSimple (block a k) := by
  by_cases hlong : 17 ≤ k
  · exact from17 a k ha hlong
  by_cases hsmall : a ≤ 2^18
  · exact boundedStart a k ha hsmall (by omega)
  by_cases hb : a ≤ 2^26
  · exact bitRows a k (by omega) (by omega) hk (by omega)
  by_cases hs : a+k-1 ≤ k^2
  · exact belowSquare a k ha (by omega) hs
  obtain _ | m := k
  · omega
  exact teenFar a m ha (by omega) (by omega) (by omega) (by omega)

theorem from15Ioc : ¬ ∃ k : ℕ, 15 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (from15 (n+1) k (by omega) hk) hn

theorem remaining14 (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    k ≤ 14 ∧ 2^18 ≤ n ∧ k^2 < n+k := by
  refine ⟨?_,counterexampleRegion n k hk h⟩
  by_contra! hbig
  exact from15Ioc ⟨k,hbig,n,h⟩

#print axioms teenFar
#print axioms from15
#print axioms from15Ioc
#print axioms remaining14
end Erdos137.Beal

namespace Erdos137.Beal
open Real Finset

theorem twoFar (a m : ℕ) (ha : 1 ≤ a) (hl : 12 ≤ m) (hu : m ≤ 13)
    (hbig : 2^(twoBits m) < a) (hx : (m+1)^2 < a+m) : HasSimple (block a (m+1)) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨u,v,D,hv,hd,ht0⟩ := twoData m (by omega)
  obtain ⟨j,hj⟩ := existsPeaks a m
  have hq : (0:ℝ) < 2/25 := by norm_num
  have hq' : (2:ℝ)/25 < 1 := by norm_num
  let B : BlockData := {
    a := a, m := m, ha := ha, power := h, j := j, peak := hj,
    u := fun i => (u i : ℝ)/1000000, hu := fun _ => by positivity,
    l := 0.1, r := 0.19, hl := by norm_num,
    bounds := by
      intro i hi
      have h1 : (100000:ℝ) ≤ u i := by exact_mod_cast (hv i hi).1
      have h2 : (u i:ℝ) ≤ 190000 := by exact_mod_cast (hv i hi).2.1
      constructor <;> linarith,
    b := band (2/25) hq hq', margin := by
      rw [width]
      linarith only [twoMargin a m hbig hl hu hx] }
  have hc := scalarComparison B (by change 1 ≤ m; omega) _ hq hq' rfl
  have hg := globalLoss a m ha h j hj _ _ (fun i _ => by positivity) hd
  have ht := (ht0 a hbig).trans_le hg
  apply (not_lt_of_ge hc)
  refine ht.trans_le (sum_le_sum ?_)
  intro p hp
  exact mul_le_mul_of_nonneg_left
    (smallPoint m (j p) (u (j p)) (v (j p)) (by omega) (hj p).1 (hv _ (hj p).1).2.2)
    (primeMass_nonneg a j p (Nat.mem_primeFactors.mp hp).1)


theorem large13 (n : ℕ) (hn : 2^55 ≤ n) : HasSimple (block (n+1) 13) := by
  exact twoFar (n+1) 12 (by omega) (by decide) (by decide)
    (by norm_num [twoBits]; omega) (by omega)

theorem large14 (n : ℕ) (hn : 2^35 ≤ n) : HasSimple (block (n+1) 14) := by
  exact twoFar (n+1) 13 (by omega) (by decide) (by decide)
    (by norm_num [twoBits]; omega) (by omega)

#print axioms twoFar
#print axioms large13
#print axioms large14
end Erdos137.Beal

namespace Erdos137.Beal
open Finset

theorem from14 (n k : ℕ) (hk : 14 ≤ k) : HasSimple (block (n+1) k) := by
  by_cases h : 15 ≤ k
  · exact from15 _ k (by omega) h
  have he : k = 14 := by omega
  subst k
  by_cases hn : n < 2^35
  · exact closeStride strideRows n hn
  exact large14 n (by omega)

theorem from14Ioc : ¬ ∃ k : ℕ, 14 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Finset.Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (from14 n k hk) hn

theorem remaining13 (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    (k ≤ 12 ∨ k = 13 ∧ n < 2^55) ∧ 2^18 ≤ n ∧ k^2 < n+k := by
  refine ⟨?_,counterexampleRegion n k hk h⟩
  have hu : k < 14 := by
    by_contra! hbig
    exact from14Ioc ⟨k,hbig,n,h⟩
  by_cases h12 : k ≤ 12
  · exact Or.inl h12
  have he : k = 13 := by omega
  subst k
  refine Or.inr ⟨rfl,?_⟩
  by_contra! hn
  rw [← block_Ioc] at h
  exact (simple_iff _).mp (large13 n hn) h

#print axioms strideRows
#print axioms from14
#print axioms from14Ioc
#print axioms remaining13
end Erdos137.Beal

namespace Erdos137.Beal
open Real Finset

theorem radiusComparison (B : BlockData) (hm : B.m = 12) (q : ℝ) (hq : 0 < q)
    (hu : q < 1) (hb : B.b = band q hq hu) :
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, radiusBenefit B q p) ≤
      (1-q)*(2*log (B.a+B.m : ℕ) - log (5/2) - 2*log q) +
        2*(-(1-q)*(eulerMascheroniConstant+log (2*π)) - q*log q - (1-q)*log (1-q)) := by
  let K := CyclotomicField 4 ℚ
  have hcycl : IsCyclotomicExtension {4} ℚ K := by
    convert! CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have : IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by decide)
  exact radiusScalar K B hm q hq hu hb (Spectral.inequality _)

theorem above47 (a : ℕ) (ha : 2^47 < a) : HasSimple (block a 13) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨u,v,D,hv,hd,ht⟩ := radiusData
  obtain ⟨j,hj⟩ := existsPeaks a 12
  have hq : (0:ℝ) < 3/32 := by norm_num
  have hq' : (3:ℝ)/32 < 1 := by norm_num
  let B : BlockData := {
    a := a, m := 12, ha := by omega, power := h, j := j, peak := hj,
    u := fun i => (u i : ℝ)/1000000, hu := fun _ => by positivity,
    l := 0.12, r := 0.22, hl := by norm_num,
    bounds := by
      intro i hi
      have h1 : (120000:ℝ) ≤ u i := by exact_mod_cast (hv i hi).1
      have h2 : (u i:ℝ) ≤ 220000 := by exact_mod_cast (hv i hi).2.1
      constructor <;> linarith,
    b := band (3/32) hq hq', margin := by
      rw [width]
      exact radiusMargin a ha }
  have hc := radiusComparison B rfl _ hq hq' rfl
  have hg := globalLoss a 12 (by omega) h j hj _ _ (fun i _ => by positivity) hd
  apply (not_lt_of_ge hc)
  refine ((ht a ha).trans_le hg).trans_le (sum_le_sum ?_)
  intro p hp
  have hi := (hj p).1
  have hr := radiusPoint (j p) (u (j p)) (v (j p)) hi (hv _ hi)
  change primeMass a j p * _ ≤ primeMass a j p *
    (gain (3/32) ((u (j p):ℝ)/1000000) - ((u (j p):ℝ)/1000000) *
      (log (radiusNorm (((12:ℕ):ℝ) - j p))/2))
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hr (primeMass_nonneg a j p (Nat.mem_primeFactors.mp hp).1)

theorem from13OfGrid (g : GridBox 0 (2^22) 0 (2^14)) (n k : ℕ) (hk : 13 ≤ k) :
    HasSimple (block (n+1) k) := by
  by_cases h : 14 ≤ k
  · exact from14 n k h
  have he : k = 13 := by omega
  subst k
  by_cases hs : n+1 ≤ 2^18
  · exact boundedStart (n+1) 13 (by omega) hs (by decide)
  by_cases hb : n+1 ≤ 2^47
  · exact gridConclusion g _ (by omega) hb
  exact above47 _ (by omega)

#print axioms radiusComparison
#print axioms above47
#print axioms from13OfGrid
end Erdos137.Beal

namespace Erdos137.Beal
open Finset

theorem from13 (n k : ℕ) (hk : 13 ≤ k) : HasSimple (block (n+1) k) :=
  from13OfGrid gridDone n k hk

theorem from13Ioc : ¬ ∃ k : ℕ, 13 ≤ k ∧ ∃ n : ℕ,
    Powerful (∏ x ∈ Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (from13 n k hk) hn

theorem remaining12 (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Ioc n (n+k), x)) :
    k ≤ 12 ∧ 2^18 ≤ n ∧ ∃ j : ℕ, j+2 < k ∧ Restricted (n+1+j) := by
  have hu : k ≤ 12 := by
    by_contra! hn
    exact from13Ioc ⟨k,hn,n,h⟩
  have hn := (counterexampleRegion n k hk h).1
  rw [← block_Ioc] at h
  exact ⟨hu,hn,restrictedWindow (n+1) k hk hu h⟩

/-- The only input here is the explicitly named triple classification. -/
theorem ofClassification (hc : Classification) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) := by
  rintro ⟨k,hk,n,hn⟩
  have hu := (remaining12 n k hk hn).1
  rw [← block_Ioc] at hn
  exact (simple_iff _).mp (short_of_classification hc (n+1) k (by omega) hk hu) hn

#print axioms gridDone
#print axioms from13
#print axioms from13Ioc
#print axioms remaining12
#print axioms ofClassification
end Erdos137.Beal

namespace Erdos137.Beal
open Finset

/-- All remaining counterexamples require a restricted triple beyond the
initial search. A square centre at or below the stated cutoff is impossible. -/
theorem remainingTriple (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Ioc n (n+k), x)) :
    k ≤ 12 ∧ 2^18 ≤ n ∧ ∃ a : ℕ, n+1 ≤ a ∧ a+2 ≤ n+k ∧ Restricted a ∧
      ∀ x : ℕ, a+1 = x^2 → 2^68 < a+1 := by
  obtain ⟨hu,hn,j,hj,hr⟩ := remaining12 n k hk h
  refine ⟨hu,hn,n+1+j,by omega,by omega,hr,?_⟩
  intro x he
  by_contra! hb
  have := squareDone (n+1+j) x (by omega) hr he hb
  omega

/-- Conditional on one analytic inequality and two finite computations. -/
theorem ofMixedAndTables (height : MixedInput) (direct : DirectPart) (split : SplitPart) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) :=
  ofClassification (classifyCore (heightInput_of_mixed height)
    (coreRowsOfPlans (planResultsOfParts direct split)) squareDone)

#print axioms Erdos137.weakCore
#print axioms Erdos137.squareDone
#print axioms Erdos137.heightInput_of_mixed
#print axioms Erdos137.boundedCenter
#print axioms Erdos137.coreBound
#print axioms Erdos137.classifyCore
#print axioms Erdos137.coreRowsOfPlans
#print axioms Erdos137.pellRowEnd
#print axioms Erdos137.planResultsOfParts
#print axioms remainingTriple
#print axioms ofMixedAndTables
end Erdos137.Beal

namespace Erdos137.Beal
open Finset

theorem bounded_end (n k : ℕ) (hk : 3 ≤ k) (hend : n+k ≤ 2^44+1) :
    ¬ Powerful (∏ x ∈ Ioc n (n+k), x) := by
  intro h
  have hu := (remaining12 n k hk h).1
  rw [← block_Ioc] at h
  exact (simple_iff _).mp (short_low (n+1) k (by omega) hk hu (by omega)) h

theorem remainingHeight (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Ioc n (n+k), x)) :
    k ≤ 12 ∧ 2^44+1 < n+k ∧ ∃ a : ℕ, n+1 ≤ a ∧ a+2 ≤ n+k ∧ Restricted a ∧
      2^44 < a+1 ∧ ∀ x : ℕ, a+1 = x^2 → 2^68 < a+1 := by
  obtain ⟨hu,hn,a,ha,hb,hr,hs⟩ := remainingTriple n k hk h
  refine ⟨hu,lt_of_not_ge (fun he => bounded_end n k hk he h),a,ha,hb,hr,?_,hs⟩
  by_contra! he
  have := restricted_low a (by omega) hr he
  omega

theorem ofHeight (hh : HeightInput) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) :=
  ofClassification (classificationOfHeight hh)

#print axioms bounded_end
#print axioms remainingHeight
#print axioms ofHeight
end Erdos137.Beal
