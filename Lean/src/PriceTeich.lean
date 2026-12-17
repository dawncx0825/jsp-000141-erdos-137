import OAI.NumberTheory.Beal.JetBounds.Aligned

/- Multiplicity-weighted extension of Prism.common_teich from OpenAI math
d8a83e95, OAI/NumberTheory/Beal/Jets/Prism.lean (Apache 2.0). -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Finset NumberField
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α : Type} (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ)

def massOrder (S : Finset α) (m : α → ℕ) := ∑ i ∈ S, (m i:ℝ)

def toll (a : P.R) := ∑ i ∈ S, (m i:ℝ) * P.w (σ i) a

theorem toll_pos (a : P.R) : 0 ≤ toll P S σ m a :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)

theorem complement {a : P.R} (hm : ∀ i ∈ S, 0 < m i) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ z c : P.R, P.isTeich z ∧ z ≠ 0 ∧ (∀ i, P.w i z = toll P S σ m a) ∧
      (∀ i ∈ S, P.eta (σ i)^m i ∣ z-a*c) ∧ (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      toll P S σ m a + toll P S σ m c = massOrder S m * toll P S σ m a := by
  let t := fun i => P.teich (σ i).1 (P.ev (σ i) a)
  have hl (i) : P.isTeich (t i) := P.isTeich_teich ..
  have he (i) : P.ev (σ i) (t i) = P.ev (σ i) a := P.ev_teich _ _ _ (P.norm_ev_le_one ..)
  have hn j i (hi : i ∈ S) : P.ev j (t i ^ m i) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.teich_ne (hl i)
      (fun ht => ha i hi ((he i).symm.trans (by rw [ht,map_zero]))) j)
  let z := ∏ i ∈ S, t i ^ m i
  have hz : P.isTeich z := P.teich_prod S _ fun i _ => P.teich_pow (hl i) _
  have hv (j) : P.ev j z ≠ 0 := by
    rw [show z = _ from rfl,map_prod]
    exact prod_ne_zero_iff.mpr (hn j)
  have hzn : z ≠ 0 := fun h => hv (0,Classical.ofNonempty) (by rw [h,map_zero])
  have hw (j) : P.w j z = toll P S σ m a := by
    rw [show z = _ from rfl,P.w_prod _ _ _ (hn j),toll]
    refine sum_congr rfl fun i _ => ?_
    rw [P.w_pow,P.teich_w (hl i) j (σ i),Prism.w,he,Prism.w]
  obtain ⟨c,hc⟩ : a ∣ z - ∏ i ∈ S, (t i - a)^m i := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [z,map_prod]
  have hd i (hi : i ∈ S) : P.eta (σ i)^m i ∣ z-a*c := by
    rw [← hc,sub_sub_cancel]
    refine dvd_trans (pow_dvd_pow_of_dvd ?_ (m i)) (dvd_prod_of_mem (fun j => (t j-a)^m j) hi)
    rw [← P.ker,map_sub,he,sub_self]
  have heq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero,← map_sub,P.ker]
    exact (dvd_pow_self _ (hm i hi).ne').trans (hd i hi)
  have hc' i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have h := hv (σ i)
    rw [heq i hi,map_mul] at h
    exact right_ne_zero_of_mul h
  refine ⟨z,c,hz,hzn,hw,hd,hc',?_⟩
  conv_lhs => rw [toll,toll,← sum_add_distrib]
  rw [massOrder,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add,← P.w_mul (ha i hi) (hc' i hi),← hw (σ i),Prism.w,Prism.w,heq i hi]

end
end Erdos137.Price
#print axioms Erdos137.Price.complement
