import JSP300.Height

namespace Erdos364.Score
open Real
noncomputable section

/-- m times the optimized J_m of §15 for b = sqrt 3. -/
def gain (m : ℝ) : ℝ := (4 * √(m^2-1) - 2*m) / √3

def localGain (p m : ℕ) : ℝ :=
  if p = 2 then (m-1 : ℝ) * (2 / √3)
  else if p = 3 then
    if m = 0 then -(7 / √3) / 2 else gain (2*((m:ℝ)-1)) / 2
  else gain m

def support (n : ℕ) := insert 3 n.primeFactors

def total (n : ℕ) : ℝ :=
  ∑ p ∈ support n, localGain p (n.factorization p) * log p

/-- Only the large-center upper estimate is required. Inactive 3 is charged
the entire allowed loss, regardless of the two neighboring valuations. -/
def FrameEstimate : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n →
    total n ≤ (7/√3) * ((log n + log 2)/6 + 0.00009 + log 72 + log 8 - 4*0.962)

lemma root_bounds : 1.73205 < √3 ∧ √3 < 1.73206 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma gain_two : 0.845 * 2 ≤ gain 2 := by
  unfold gain
  rw [show (2:ℝ)^2-1=3 by norm_num, le_div_iff₀ (by positivity)]
  linarith [root_bounds.1]

lemma gain_large (m : ℝ) (hm : 3 ≤ m) : 1.02 * m ≤ gain m := by
  have hs := Real.sq_sqrt (show 0 ≤ m^2 - 1 by nlinarith)
  have hl : 0.942 * m ≤ √(m^2 - 1) := by
    nlinarith [Real.sqrt_nonneg (m^2-1), sq_nonneg (m-3)]
  unfold gain
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left root_bounds.2.le (show 0 ≤ m by linarith)]

def loss (p : ℕ) : ℝ := (if p = 2 then 0.76 else 0) + (if p = 3 then 2.021 else 0)

lemma local_bound (p m : ℕ) (hm : 2 ≤ m ∨ (p = 3 ∧ m = 0)) :
    0.845*m + 0.513*(↑(m%2 : ℕ) : ℝ) ≤ localGain p m + loss p := by
  rcases hm with hm|⟨rfl,rfl⟩
  · have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
    have ho : (↑(m%2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m%2 ≤ 1)
    have hs : (1.154:ℝ) ≤ 2 / √3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [root_bounds.2]
    by_cases h : p = 2
    · subst p
      norm_num [localGain,loss]
      have ht := mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ m-1)
      rcases hm.eq_or_lt with he|hl
      · subst m; norm_num at ht ⊢; linarith
      have : (3:ℝ) ≤ m := by exact_mod_cast hl
      linarith
    by_cases g : p = 3
    · subst p
      have hn : m ≠ 0 := by omega
      norm_num [localGain,loss,hn]
      rcases hm.eq_or_lt with he|hl
      · subst m; norm_num; linarith [gain_two]
      have : (3:ℝ) ≤ m := by exact_mod_cast hl
      linarith [gain_large (2*(m-1 : ℝ)) (by linarith)]
    simp only [localGain,loss,h,g,ite_false]
    rcases hm.eq_or_lt with he|hl
    · subst m; norm_num; linarith [gain_two]
    have : (3:ℝ) ≤ m := by exact_mod_cast hl
    linarith [gain_large m this]
  · norm_num [localGain,loss]
    have hh : (7:ℝ) / √3 ≤ 4.042 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [root_bounds.1]
    linarith

lemma expand {n : ℕ} {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    log n = ∑ p ∈ s, (n.factorization p : ℝ) * log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finset.sum_subset hs
  intro p _ hp
  have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [h]

lemma lower {n a b : ℕ} (h : Triple n) (f : Rep n a b) :
    0.845*log n + 0.513*log b ≤ total n + 0.76*log 2 + 2.021*log 3 := by
  have hn := Nat.zero_lt_one.trans h.big
  have hsub : n.primeFactors ⊆ support n := Finset.subset_insert _ _
  have hsub' : b.primeFactors ⊆ support n := by
    apply Finset.Subset.trans _ hsub
    apply Nat.primeFactors_mono _ hn.ne'
    rw [f.eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have h2 : 2 ∈ support n := hsub (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h.four, hn.ne'⟩)
  have h3 : 3 ∈ support n := Finset.mem_insert_self _ _
  have loss_sum : (∑ p ∈ support n, loss p * log p) = 0.76*log 2 + 2.021*log 3 := by
    simp [loss, add_mul, ite_mul, Finset.sum_add_distrib,h2,h3]
  rw [add_assoc, ← loss_sum, expand hsub, expand hsub', total, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have aux : p.Prime ∧ (2 ≤ n.factorization p ∨ (p = 3 ∧ n.factorization p = 0)) := by
    by_cases hm : p ∈ n.primeFactors
    · have H := Nat.mem_primeFactors.mp hm
      exact ⟨H.1, .inl ((H.1.pow_dvd_iff_le_factorization hn.ne').mp
        (powerful_iff.mp h.mid p H.1 H.2.1))⟩
    · have e : p = 3 := (Finset.mem_insert.mp hp).resolve_right hm
      exact ⟨e.symm ▸ Nat.prime_three, .inr ⟨e,Finsupp.notMem_support_iff.mp hm⟩⟩
  rw [f.parity, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (local_bound p _ aux.2)
    (log_nonneg (by exact_mod_cast aux.1.pos))

lemma upper {n : ℕ} (h : Triple n) (he : FrameEstimate) (hl : 27.4 ≤ log n) :
    total n ≤ 0.674 * log n + 10.607 := by
  have hR : (7:ℝ) / √3 ≤ 4.042 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [root_bounds.1]
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h72 : log 72 = 3*log 2 + 2*log 3 := by
    rw [show (72:ℝ) = 8*3^2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, h8]; norm_num
  apply le_trans (he n h hl)
  rw [h72,h8]
  apply le_trans (mul_le_mul_of_nonneg_right hR ?_)
  · linarith [log_two_lt_d9,log_three_lt_d9]
  · linarith [log_two_gt_d9,log_three_gt_d9]

theorem height (he : FrameEstimate) : HeightBound := by
  intro n a b h f
  have hn := Nat.zero_lt_one.trans h.big
  have hb := f.bpos
  have hL : log n + 3*log b < 114*log 2 := by
    rcases lt_or_ge (log n) 27.4 with hl|hl
    · have hbn : b^3 ≤ n := by
        rw [f.eq]
        exact Nat.le_mul_of_pos_left _ (pow_pos f.apos _)
      have hlog := Real.log_le_log (by positivity : 0 < (b:ℝ)^3)
        (by exact_mod_cast hbn : (b:ℝ)^3 ≤ n)
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith [log_two_gt_d9]
    · linarith [lower h f, upper h he hl, log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have hr : log (↑(n*b^3) : ℝ) < log ((2:ℝ)^114) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    exact hL
  have H := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hr
  exact_mod_cast H.le
end
end Erdos364.Score
