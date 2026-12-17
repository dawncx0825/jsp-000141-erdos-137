import Erdos137.HeightTable
import Erdos137.SmallCost

open Real
namespace Erdos137
namespace Mixed

/-- The integrated two-order gain, q = 3/25, l = 3/10 and R = 79/50. -/
noncomputable def rate (w d : ℝ) : ℝ :=
  (100/79)*(d*(w/d-3/10) - w*log (w/d) + w-3/25 +
    w/2*log ((3/10)*(3/25)/w^2) - w*log 2)

noncomputable def Y := rate (11/50) (1/2)
noncomputable def Z := rate (1/4) (2/3)

private noncomputable def F (x : ℝ) := x*log x

private noncomputable def diag (a b r : ℝ) :=
  r^2/2 * (F b-F a-F (b-a)+(b-a)*(log 12/2-(eulerMascheroniConstant+log (2*π))))

private noncomputable def overlap (a b c d u : ℝ) :=
  max 0 (min b (d/u)-max a (c/u))

private noncomputable def pair (a b r c d s : ℝ) :=
  r*s/4 * (F (b+d)-F (b+c)-F (a+d)+F (a+c)) +
  r*s/2 * (log 2 * (overlap a b c d 2 + overlap a b c d 4 + overlap a b c d 8) +
    log 3 * overlap a b c d 3)

/-- Both diagonal terms, one adjacent pair, and four ordered pairs for the
reflection and contact terms. The contact at ratio eight is included. -/
noncomputable def cost : ℝ :=
  let q : ℝ := 3/25
  let l : ℝ := 3/10
  diag q l 1 + diag l 1 2 - (F (1-q)-F (l-q)-F (1-l)+F (l-l)) +
    pair q l 1 q l 1 + pair q l 1 l 1 2 +
    pair l 1 2 q l 1 + pair l 1 2 l 1 2

noncomputable def K := cost / (79/50) + log 2/6 + 0.00009

/-- Dyadic range reduction for the finite list of rational logarithms. -/
private theorem logBounds (x : ℚ) (n m : ℕ) (lo hi : ℚ) (hx : 0 < x)
    (ha : 1 ≤ x*2^n/2^m) (hb : x*2^n/2^m ≤ 2)
    (hl : lo + (n:ℚ)*0.693147181 - (m:ℚ)*0.693147180 ≤
      Beal.logLo ((x*2^n/2^m-1)/(x*2^n/2^m+1)))
    (hu : Beal.logHi ((x*2^n/2^m-1)/(x*2^n/2^m+1)) ≤
      hi + (n:ℚ)*0.693147180 - (m:ℚ)*0.693147181) :
    (lo:ℝ) ≤ log (x:ℝ) ∧ log (x:ℝ) ≤ (hi:ℝ) := by
  have h := Beal.logCert (x*2^n/2^m) ha hb
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  have h' := And.intro (hl'.trans h.1) (h.2.trans hu')
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  push_cast at h'
  rw [log_div (by positivity) (by positivity), log_mul hx'.ne' (by positivity),
      log_pow, log_pow] at h'
  have h₂ : 0.693147180 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₃ : log 2 ≤ 0.693147181 := by linarith [log_two_lt_d9]
  constructor <;> linarith only [h'.1,h'.2,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m)]

private theorem b3_10 : -120397283/100000000 ≤ log (3/10) ∧
    log (3/10) ≤ -120397278/100000000 := by
  have h := logBounds (3/10) 2 0 (-120397283/100000000) (-120397278/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b3_25 : -212026356/100000000 ≤ log (3/25) ∧
    log (3/25) ≤ -212026351/100000000 := by
  have h := logBounds (3/25) 4 0 (-212026356/100000000) (-212026351/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b9_50 : -171479845/100000000 ≤ log (9/50) ∧
    log (9/50) ≤ -171479840/100000000 := by
  have h := logBounds (9/50) 3 0 (-171479845/100000000) (-171479840/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b12 : 248490662/100000000 ≤ log (12) ∧
    log (12) ≤ 248490667/100000000 := by
  have h := logBounds (12) 0 3 (248490662/100000000) (248490667/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b3_5 : -51082565/100000000 ≤ log (3/5) ∧
    log (3/5) ≤ -51082560/100000000 := by
  have h := logBounds (3/5) 1 0 (-51082565/100000000) (-51082560/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b21_50 : -86750059/100000000 ≤ log (21/50) ∧
    log (21/50) ≤ -86750054/100000000 := by
  have h := logBounds (21/50) 2 0 (-86750059/100000000) (-86750054/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b6_25 : -142711638/100000000 ≤ log (6/25) ∧
    log (6/25) ≤ -142711633/100000000 := by
  have h := logBounds (6/25) 3 0 (-142711638/100000000) (-142711633/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b3 : 109861226/100000000 ≤ log (3) ∧
    log (3) ≤ 109861231/100000000 := by
  have h := logBounds (3) 0 1 (109861226/100000000) (109861231/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b22_25 : -12783340/100000000 ≤ log (22/25) ∧
    log (22/25) ≤ -12783335/100000000 := by
  have h := logBounds (22/25) 1 0 (-12783340/100000000) (-12783335/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b7_10 : -35667497/100000000 ≤ log (7/10) ∧
    log (7/10) ≤ -35667492/100000000 := by
  have h := logBounds (7/10) 1 0 (-35667497/100000000) (-35667492/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b13_10 : 26236424/100000000 ≤ log (13/10) ∧
    log (13/10) ≤ 26236429/100000000 := by
  have h := logBounds (13/10) 0 0 (26236424/100000000) (26236429/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b28_25 : 11332866/100000000 ≤ log (28/25) ∧
    log (28/25) ≤ 11332871/100000000 := by
  have h := logBounds (28/25) 0 0 (11332866/100000000) (11332871/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b11_25 : -82098058/100000000 ≤ log (11/25) ∧
    log (11/25) ≤ -82098053/100000000 := by
  have h := logBounds (11/25) 2 0 (-82098058/100000000) (-82098053/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b90_121 : -29598090/100000000 ≤ log (90/121) ∧
    log (90/121) ≤ -29598085/100000000 := by
  have h := logBounds (90/121) 1 0 (-29598090/100000000) (-29598085/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b3_8 : -98082928/100000000 ≤ log (3/8) ∧
    log (3/8) ≤ -98082923/100000000 := by
  have h := logBounds (3/8) 2 0 (-98082928/100000000) (-98082923/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

private theorem b72_125 : -55164764/100000000 ≤ log (72/125) ∧
    log (72/125) ≤ -55164759/100000000 := by
  have h := logBounds (72/125) 1 0 (-55164764/100000000) (-55164759/100000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Beal.logLo]) (by norm_num [Beal.logHi,Beal.logLo])
  push_cast at h
  exact h

theorem Y_bounds : 0.209576 ≤ Y ∧ Y ≤ 0.209577 := by
  norm_num [Y,rate]
  constructor <;> linarith only [b11_25.1,b11_25.2,b90_121.1,b90_121.2,
    log_two_gt_d9,log_two_lt_d9]

theorem Z_lower : 0.231600 ≤ Z := by
  norm_num [Z,rate]
  linarith only [b3_8.2,b72_125.1,log_two_lt_d9]

set_option maxHeartbeats 1200000 in
theorem K_upper : K ≤ 0.40664 := by
  norm_num [K,cost,diag,F,pair,overlap,max_def,min_def]
  linarith only [Beal.smallGamma,b3_10.1,b3_25.1,b9_50.2,b12.2,b3_5.2,b21_50.2,b6_25.2,
    log_two_lt_d9,b3.2,b22_25.1,b7_10.1,b13_10.1,b28_25.1]

/-- Uniform local correction at the two ramified primes, using Δ ≤ 1
whenever the valuation of the centre is zero. -/
noncomputable def localCost (y : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 70/79 else if m = 1 then y+35/79 else y

noncomputable def highMass (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p),
    (n.factorization p : ℝ) * log (p : ℝ)

private theorem highMass_nonneg (n : ℕ) : 0 ≤ highMass n := by
  apply Finset.sum_nonneg
  intro p hp
  have hp5 := (Finset.mem_filter.mp hp).2.1
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))

private theorem local_upper (m : ℕ) : localCost Y m ≤ localCost 0.209577 m := by
  unfold localCost
  split_ifs <;> linarith only [Y_bounds.2]

set_option maxHeartbeats 700000 in
theorem budget (i j : ℕ) :
    K + localCost Y i * log 2 + localCost Y j * log 3 ≤
      (0.042909/10) * (cap i j : ℝ) * log 2 := by
  have hl₂ := mul_le_mul_of_nonneg_right (local_upper i) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hl₃ := mul_le_mul_of_nonneg_right (local_upper j) (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  refine (add_le_add (add_le_add K_upper hl₂) hl₃).trans ?_
  unfold cap localCost
  split_ifs <;> norm_num <;> linarith only [log_two_gt_d9,log_two_lt_d9,b3.2]

theorem toCap (n : ℕ) (hn : 1 ≤ n)
    (hm : (Y-1/6) * log (n:ℝ) + (Z-Y)*highMass n ≤ K +
      localCost Y (n.factorization 2) * log 2 + localCost Y (n.factorization 3) * log 3) :
    10 * log (n:ℝ) + 5 * highMass n ≤
      (cap (n.factorization 2) (n.factorization 3) : ℝ) * log 2 := by
  have h₁ : 0.042909 ≤ Y-1/6 := by linarith only [Y_bounds.1]
  have h₂ : 0.042909/2 ≤ Z-Y := by linarith only [Z_lower,Y_bounds.2]
  have h₃ := add_le_add
    (mul_le_mul_of_nonneg_right h₁ (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))))
    (mul_le_mul_of_nonneg_right h₂ (highMass_nonneg n))
  linarith only [h₃.trans (hm.trans (budget _ _))]

end Mixed
open Mixed

/-- The restricted instance of the weighted height inequality. The
geometric comparison and stability are still hypotheses. -/
def MixedInput : Prop :=
  ∀ a : ℕ, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
    (Y-1/6) * log ((a+1:ℕ):ℝ) + (Z-Y)*highMass (a+1) ≤ K +
      localCost Y ((a+1).factorization 2) * log 2 + localCost Y ((a+1).factorization 3) * log 3

theorem heightInput_of_mixed (h : MixedInput) : HeightInput := by
  intro a ha hr hb
  exact toCap (a+1) (by omega) (h a ha hr hb)

end Erdos137

#print axioms Erdos137.heightInput_of_mixed
