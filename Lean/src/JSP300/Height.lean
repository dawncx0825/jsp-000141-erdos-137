import JSP300.Reduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Erdos364
open Nat hiding log
open Real
noncomputable section

def simple (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
def third (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p => 3 ≤ n.factorization p), p
def extra (n : ℕ) := ∏ p ∈ n.primeFactors, p^(n.factorization p - 3)

theorem simple_one {n : ℕ} (hn : 0 < n) (h : Powerful n) : simple n = 1 := by
  unfold simple
  have : n.primeFactors.filter (fun p => n.factorization p = 1) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    have := powerful_valuation hn h (prime_of_mem_primeFactors hm)
    omega
  rw [this, Finset.prod_empty]

theorem powerful_product {n m : ℕ} (h : Powerful n) (g : Powerful m) :
    Powerful (n*m) := by
  apply powerful_iff.mpr
  intro p hp hd
  rcases hp.dvd_mul.mp hd with x|x
  · exact dvd_mul_of_dvd_left (powerful_iff.mp h p hp x) _
  · exact dvd_mul_of_dvd_right (powerful_iff.mp g p hp x) _

theorem Rep.third_le {n a b : ℕ} (h : Rep n a b) : b ≤ third n := by
  have hs : b.primeFactors ⊆ n.primeFactors.filter (fun p => 3 ≤ n.factorization p) := by
    intro p hp
    have hd := mem_primeFactors.mp hp
    have hv := hd.1.factorization_pos_of_dvd h.bpos.ne' hd.2.1
    have hn : n ≠ 0 := by rw [h.eq]; exact mul_ne_zero (pow_ne_zero _ h.apos.ne') (pow_ne_zero _ h.bpos.ne')
    refine Finset.mem_filter.mpr ⟨primeFactors_mono ?_ hn hp, ?_⟩
    · rw [h.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 3 ≠ 0)) _
    · rw [h.val]; omega
  have ht : 0 < third n := Finset.prod_pos fun _ hp =>
    (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  apply Nat.le_of_dvd ht
  exact (prod_primeFactors_of_squarefree h.sf) ▸
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs)

def slope : ℝ := (2 - 2 / √3) - (8 * √3 / 3 - 1 / √3) / 6
def logWeight (n : ℕ) : ℝ :=
  log n + 3.09 * log (third n) + 1.801 * log (extra n)

/-- The D=1, even-center rows of OpenAI's progression inequality, in log form. -/
def ProgressionEstimate : Prop :=
  ∀ n : ℕ, 1 < n → 4 ∣ n →
    slope * logWeight n <
      (if n.factorization 2 = 2 then 13.1952 else 13.3491) +
      (2 - 2 / √3) * log (simple n) +
      ((8 * √3 / 3 - 1 / √3) / 2) * log (simple ((n-1)*(n+1)))

theorem slope_lower : 0.1717 < slope := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < √3 := by positivity
  have hl : 1.73205 < √3 := by nlinarith
  unfold slope
  field_simp
  nlinarith

theorem Rep.log_le {n a b : ℕ} (h : Rep n a b) (hn : 0 < n) :
    log (↑(n*b^3) : ℝ) ≤ logWeight n := by
  have he : 0 < extra n := Finset.prod_pos fun _ hp =>
    pow_pos (prime_of_mem_primeFactors hp).pos _
  have hb := h.bpos
  have he' : (1:ℝ) ≤ extra n := by exact_mod_cast he
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (b:ℝ) ≤ third n := by exact_mod_cast h.third_le
  have hm := Real.log_le_log (by positivity : (0:ℝ) < b) ht
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  unfold logWeight
  push_cast
  linarith [Real.log_nonneg he', Real.log_nonneg hb']

theorem weight_limit (est : ProgressionEstimate) {n : ℕ} (h : Triple n) :
    slope * logWeight n < 13.3491 := by
  have hb := h.big
  have h1 := simple_one (by omega : 0 < n) h.mid
  have h2 := simple_one (Nat.mul_pos (by omega : 0 < n-1) (Nat.succ_pos n))
    (powerful_product h.left h.right)
  have he := est n hb h.four
  rw [h1,h2,Nat.cast_one,Real.log_one,mul_zero,mul_zero,add_zero,add_zero] at he
  split at he <;> linarith

theorem round_height {x : ℕ} (_hx : 0 < x) (h : slope * log x < 13.3491) :
    x < 2^113 := by
  by_contra! hbad
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^113)
    (by exact_mod_cast hbad : (2:ℝ)^113 ≤ x)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hl : 113 * (0.693:ℝ) ≤ log x := by linarith [Real.log_two_gt_d9]
  have := mul_le_mul slope_lower.le hl (by norm_num) (by linarith [slope_lower])
  linarith

theorem height_of_estimate (est : ProgressionEstimate) : HeightBound := by
  intro n a b h rep
  have hn := Nat.zero_lt_one.trans h.big
  have hp : 0 < n*b^3 := Nat.mul_pos hn (pow_pos rep.bpos _)
  have hh := mul_le_mul_of_nonneg_left (rep.log_le hn) (by linarith [slope_lower] : 0 ≤ slope)
  exact (round_height hp (hh.trans_lt (weight_limit est h))).le.trans (by decide)

theorem noTriple_of_progression (est : ProgressionEstimate) (complete : EnumerationComplete) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) :=
  noTriple_of_bounds (height_of_estimate est) complete
end
end Erdos364
