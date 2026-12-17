import UpChebRealPortions
import UpChebRealPeriod
import Mathlib.Data.Fintype.BigOperators

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section
variable {k G : ℕ}

def increment (R B : Fin (k+1) → ℝ) (j : Fin k) :=
  (R j.succ - B j.succ) - (R j.castSucc - B j.castSucc)

theorem increment_large (e D : ℕ) (M : ℝ) (he : 0 < e) (hM : 0 ≤ M) :
    ∀ᶠ G : ℕ in atTop, ∀ (R B : Fin (k+1) → ℝ),
      (∀ i, (i.val+1:ℝ)*(log G)^8 < R i ∧ R i < (i.val+1:ℝ)*(log G)^8 + 1) →
      (∀ i, 0 ≤ B i ∧ B i ≤ M) → ∀ j : Fin k,
        (150 * (D:ℝ) + 6) * (log G)^6 ≤ increment R B j/e := by
  let c := (e:ℝ)*(150*D+6)
  filter_upwards [go.eventually (eventually_ge_atTop (c+M+2)),
    go.eventually (eventually_ge_atTop 1)] with G hG hg R B hR hB j
  change c+M+2 ≤ log G at hG
  change 1 ≤ log G at hg
  have h₁ : (c+M+2)*(log G)^6 ≤ (log G)^8 := by
    have hle : c+M+2 ≤ (log G)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ (log G)^6 by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=6) hg)
    (show 0 ≤ M+2 by positivity)
  have hr := (hR j.succ).1
  have hl := (hR j.castSucc).2
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at hr hl
  unfold c at h₁
  rw [le_div_iff₀ (by positivity)]
  unfold increment
  linarith [(hB j.succ).2,(hB j.castSucc).1]

def earlier (s : Fin (k+1)) (j : Fin s.val) : Fin k :=
  j.castLE (Nat.le_of_lt_succ s.isLt)

theorem sum_increment (R B : Fin (k+1) → ℝ) (s : Fin (k+1)) (hz : B 0 = 0) :
    ∑ j : Fin s.val, increment R B (earlier s j) = R s - B s - R 0 := by
  let f := fun i : Fin (s.val+1) => R (i.castLE (Nat.succ_le_of_lt s.isLt)) - B (i.castLE (Nat.succ_le_of_lt s.isLt))
  have he := Fin.sum_univ_succ f
  rw [Fin.sum_univ_castSucc] at he
  have hx : ∀ j : Fin s.val, increment R B (earlier s j) = f j.succ - f j.castSucc :=
    fun _ => rfl
  have h0 : f 0 = R 0 := by
    change R 0 - B 0 = _
    rw [hz, sub_zero]
  have hl : f (Fin.last s.val) = R s - B s := rfl
  simp_rw [hx]
  rw [sum_sub_distrib]
  linarith

abbrev RunIndex (n : Fin k → ℕ) (e : ℕ) (s : Fin (k+1)) :=
  Σ j : Fin s.val, Fin (n (earlier s j)) × Fin e

variable {K : Type} [Field K] [NumberField K] {C : ℝ} {D : ℕ}

structure Allocation (K : Type) [Field K] [NumberField K] (C : ℝ) (D G e : ℕ)
    (p₀ : Nat.Primes) (R B : Fin (k+1) → ℝ) where
  n : Fin k → ℕ
  p : ∀ j, Fin (n j) → Nat.Primes
  w : ∀ j, Fin (n j) → ℝ
  size : ∀ j, (n j:ℝ) ≤ (25*(D:ℝ)+1)*(log G)^4
  total : ∀ j, ∑ i, w j i = increment R B j/e
  loss : ∀ j, 0 ≤ increment R B j/e - ∑ i, log (p j i).val ∧
    increment R B j/e - ∑ i, log (p j i).val < (eps G)^2
  valid : ∀ j i, p j i ≠ p₀ ∧ Eligible K C (p j i) ∧ 4*(log G)^2 < log (p j i).val ∧
    log (p j i).val ≤ w j i ∧ w j i ≤ log (p j i).val + (eps G)^2

theorem allocate (K : Type) [Field K] [NumberField K] (k e : ℕ) (M : ℝ)
    (he : 0 < e) (hM : 0 ≤ M) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (p₀ : Nat.Primes) (R B : Fin (k+1) → ℝ),
      (∀ i, (i.val+1:ℝ)*(log G)^8 < R i ∧ R i < (i.val+1:ℝ)*(log G)^8 + 1) →
      (∀ i, 0 ≤ B i ∧ B i ≤ M) → Nonempty (Allocation K C D G e p₀ R B) := by
  obtain ⟨C,D,hC,hD,hs⟩ := portions K
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hs,increment_large (k:=k) e D M he hM] with G h h' p₀ R B hr hb
  choose n p w hn hw ht hl hu hv using fun j => h p₀ _ (h' R B hr hb j)
  exact ⟨⟨n,p,w,hw,ht,fun j => ⟨hl j,hu j⟩,hv⟩⟩

namespace Allocation
variable {e : ℕ} {p₀ : Nat.Primes} {R B : Fin (k+1) → ℝ}
    (a : Allocation K C D G e p₀ R B)

def width (s : Fin (k+1)) (i : RunIndex a.n e s) :=
  a.w (earlier s i.1) i.2.1

theorem fit (s : Fin (k+1)) (he : 0 < e) (hz : B 0 = 0) :
    R s = R 0 + B s + ∑ i, a.width s i := by
  have he' : (e:ℝ) ≠ 0 := by positivity
  have ht : (∑ i, a.width s i) = ∑ j : Fin s.val, increment R B (earlier s j) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [width,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_sum,a.total,mul_div_cancel₀ _ he']
  rw [ht,sum_increment R B s hz]
  ring

end Allocation
end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.allocate
#print axioms Erdos137.PrimeSplit.Allocation.fit
