import ShiftSchedule
import ShiftLiftBook
import ScalarAsymptotic

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Sink Finset Filter
noncomputable section
variable {X M Z : ℕ} {L I : Type} {Y : ℝ}
variable [Fintype I] {G K : Type} [Field K] (F : Family G K I X) (rules : I → Rule X M L)
  (P : ∀ i, Account (F.J i) X) (A : ∀ i, Lines (F.J i) (rules i) Y Z)

def baseMass (c : I → ℝ) (r : ℕ) :=
  ∑ i, (1+r*(2*Fintype.card (F.J i)):ℕ)*c i

theorem baseMass_nonneg (c : I → ℝ) (r : ℕ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ baseMass F c r :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hc i)

theorem total_bound (c : I → ℝ) (hc : ∀ i, (P i).CoreBound (c i)) (r n w k : ℕ) :
    coreTotal F rules P A r n w k ≤ ((n:ℝ)+1) *
      (2*(Z:ℝ)*baseMass F c r+6*k*(baseMass F c r*w^2)) := by
  unfold coreTotal baseMass
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hb (l : ℕ) := (P i).bill_le ((A i).T l) ((A i).D l) w k (hc i)
  simp_rw [(A i).ht] at hb
  refine (sum_le_sum fun l _ => hb l).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,spanLines,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

variable [Countable L]
def edgeTotal (r n w k : ℕ) (t : ℝ) :=
  ∑ i, ∑ l ∈ range (spanLines r n (Fintype.card (F.J i))),
    pairCost (rules i) ((reset (A i) t).T l) ((reset (A i) t).D l) w k (F.slice i).side

theorem charged (n r d e m w k : ℕ) (B : ℝ) (hn : 0 < n) (hx : 1 ≤ X)
    (hm : 2*(X:ℝ) ≤ M-1) (hz : (Z:ℝ) ≤ B*n)
    (ht : ∑ i, Fintype.card (F.J i) = e)
    (hj : ∀ i, Fintype.card (F.J i) ≤ 2*d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ t in atTop, lineTotal F rules P A r n m w k t + edgeTotal F rules A r n w k t ≤
      coreTotal F rules P A r n w k + e*(tailScale r d X B M*index n) + ε := by
  apply ((schedule F rules P A r n m w k).small he).mono
  intro t h
  have ha : edgeTotal F rules A r n w k t ≤ e*(tailScale r d X B M*index n) :=
    family_cost F rules t Z (fun i => reset (A i) t) n r d e w k B hn hx hm hz ht hj
  linarith

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.total_bound
#print axioms Erdos137.Shift.Band.charged
