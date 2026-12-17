import Erdos137.Flags
import Erdos137.PrimeLift

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators
namespace Erdos137.Beal
variable (K : Type) [Field K] [NumberField K]

theorem blockFlagFinite (a m : ℕ) (ha : 1 ≤ a) (j : ℕ → ℕ) (hj : ∀ p, j p ≤ m)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    {v : FinPlace K | ¬ (blockFlag a m j u hu v).Null}.Finite := by
  apply (finiteAbove K (block a (m+1)).primeFactors).subset
  intro v hv
  by_contra hn
  have he := mass_off a m v.resPrime.val ha j (hj _) v.resPrime.property hn
  apply hv
  simp [Flag.Null, blockFlag, atIndex, he]

theorem blockFlagStable (a m : ℕ) (ha : 1 ≤ a) (powful : Powerful (block a (m+1)))
    (j : ℕ → ℕ) (hmax : ∀ p, j p ≤ m ∧
      ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (l r : ℝ) (hl : 0 ≤ l) (hb : ∀ i ≤ m, l ≤ u i ∧ u i ≤ r)
    (b : Band)
    (margin : 2*b.width < l*(Real.log (block a (m+1)) - Real.log m.factorial -
      Real.log (primorial m)) - 2*(r*Real.log (a+m : ℕ))) :
    Stable b (blockFlag (K := K) a m j u hu) := by
  let P := (block a (m+1)).primeFactors
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  let f : ℕ → ℝ := fun p => u (j p)*primeMass a j p
  let I : ℕ → ℤ := fun p => (m : ℤ) - j p
  refine stableOfFibers b _ (above K P) (fun v => I v.resPrime.val) ?off ?cross (r*Real.log (a+m : ℕ)) ?fiber ?h
  case off =>
    intro v hv
    rw [memAbove] at hv
    have he := mass_off a m v.resPrime.val ha j (hmax _).1 v.resPrime.property hv
    simp [blockFlag, atIndex, he]
  case cross =>
    intro v _ z h
    exact atIndex_cross _ _ _ _ _ z h
  case fiber =>
    intro i
    let g : ℕ → ℝ := fun p => if I p = i then f p else 0
    have he : (∑ v ∈ above K P, if I v.resPrime.val = i then
        v.place.weight * (blockFlag a m j u hu v).w else 0) = ∑ p ∈ P, g p := by
      rw [← liftSum K P hp g]
      apply Finset.sum_congr rfl
      intro v _
      change (if I v.resPrime.val = i then v.place.weight * f v.resPrime.val else 0) =
        v.place.weight * (if I v.resPrime.val = i then f v.resPrime.val else 0)
      split <;> simp
    rw [he]
    have hr : 0 ≤ r := hl.trans ((hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2)
    by_cases hex : ∃ p, I p = i
    · obtain ⟨q,hq⟩ := hex
      have hle := mul_le_mul_of_nonneg_left (logFiber a m (j q) ha (hmax q).1 j) hr
      rw [Finset.sum_filter, Finset.mul_sum] at hle
      refine le_trans (Finset.sum_le_sum ?_) hle
      intro p h
      have hiff : I p = i ↔ j p = j q := by unfold I at hq ⊢; omega
      simp only [g,hiff,f]
      split
      · exact mul_le_mul_of_nonneg_right (hb _ (hmax p).1).2 (primeMass_nonneg a j p (hp p h))
      · simp
    · have hz : ∀ p, g p = 0 := fun p => ite_eq_right (fun h => hex ⟨p,h⟩)
      simp only [hz, Finset.sum_const_zero]
      exact mul_nonneg hr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+m by omega)))
  case h =>
    change 2*b.width < (∑ v ∈ above K P, v.place.weight * f v.resPrime.val) - _
    rw [liftSum K P hp f]
    apply lt_of_lt_of_le margin
    refine sub_le_sub ?_ le_rfl
    have hle := mul_le_mul_of_nonneg_left (logActive a m ha powful j hmax) hl
    rw [Finset.mul_sum] at hle
    refine le_trans hle (Finset.sum_le_sum ?_)
    intro p h
    exact mul_le_mul_of_nonneg_right (hb _ (hmax p).1).1 (primeMass_nonneg a j p (hp p h))

end Erdos137.Beal
