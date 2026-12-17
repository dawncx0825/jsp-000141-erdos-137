import Erdos137.HeightCoeffs

namespace Erdos137.Mixed
open Real
noncomputable section

/-- Positive powers of the residue field size that can occur as strict
frequency ratios. The residue degree at the inert primes 5 and 7 is two. -/
theorem ratios (p f j : ℕ) (hp : p.Prime) (hf : 0 < f) (hj : 0 < j)
    (hinert : p = 5 ∨ p = 7 → 2 ≤ f) (hu : 3 * p^(f*j) < 25) :
    (p = 2 ∧ (p^(f*j) = 2 ∨ p^(f*j) = 4 ∨ p^(f*j) = 8)) ∨
    (p = 3 ∧ p^(f*j) = 3) := by
  have hfj : 1 ≤ f*j := Nat.mul_pos hf hj
  have hp2 := hp.two_le
  have hpp : p ≤ p^(f*j) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hfj
  have h4 : f*j < 4 := by
    by_contra! hn
    have ht : (2:ℕ)^4 ≤ p^(f*j) :=
      (Nat.pow_le_pow_left hp2 4).trans (Nat.pow_le_pow_right hp.pos hn)
    omega
  have hp8 : p ≤ 8 := by omega
  have hsmall : p = 2 ∨ p = 3 := by
    by_contra hn
    have hi : p = 5 ∨ p = 7 := by
      have hn4 : p ≠ 4 := fun e => (show ¬ Nat.Prime 4 by decide) (e ▸ hp)
      have hn6 : p ≠ 6 := fun e => (show ¬ Nat.Prime 6 by decide) (e ▸ hp)
      have hn8 : p ≠ 8 := fun e => (show ¬ Nat.Prime 8 by decide) (e ▸ hp)
      omega
    have he : 2 ≤ f*j := (hinert hi).trans (Nat.le_mul_of_pos_right _ hj)
    have ht : 5^2 ≤ p^(f*j) :=
      (Nat.pow_le_pow_left (by omega : 5 ≤ p) 2).trans (Nat.pow_le_pow_right hp.pos he)
    omega
  generalize f*j = k at *
  rcases hsmall with rfl|rfl <;> interval_cases k <;> norm_num at *

def contact (p : ℕ) : ℝ :=
  if p = 2 then (7/10)*log 2 else if p = 3 then (37/150)*log 3 else 0

def orderSquare : ℝ := (3/10-3/25) + 4*(1-3/10)

private def ent (x : ℝ) := x*log x
private def same (a b r : ℝ) :=
  r^2/2 * (ent b-ent a-ent (b-a)-(b-a)*(eulerMascheroniConstant+log (2*π)))
private def reflected (a b r c d s : ℝ) :=
  r*s/4 * (ent (b+d)-ent (b+c)-ent (a+d)+ent (a+c))

def archCost : ℝ :=
  let q : ℝ := 3/25
  let l : ℝ := 3/10
  same q l 1 + same l 1 2 - (ent (1-q)-ent (l-q)-ent (1-l)+ent (l-l)) +
    reflected q l 1 q l 1 + reflected q l 1 l 1 2 +
    reflected l 1 2 q l 1 + reflected l 1 2 l 1 2

private def sameFull (a b r : ℝ) :=
  r^2/2*(ent b-ent a-ent (b-a)+(b-a)*(log 12/2-(eulerMascheroniConstant+log (2*π))))
private def lengthAt (a b c d u : ℝ) := max 0 (min b (d/u)-max a (c/u))
private def fullPair (a b r c d s : ℝ) :=
  reflected a b r c d s +
  r*s/2 * (log 2 * (lengthAt a b c d 2 + lengthAt a b c d 4 + lengthAt a b c d 8) +
    log 3 * lengthAt a b c d 3)

/-- Decompose the mixed scalar cost into the three charges in the
localized master inequality. The 2-adic overlap at ratio 8 contributes
log(2)/200, in addition to 113 log(2)/200 and 13 log(2)/100. -/
theorem cost_split :
    cost = archCost + (contact 2 + contact 3) + log 12/4 * orderSquare := by
  have he : cost =
      (let q : ℝ := 3/25
       let l : ℝ := 3/10
       sameFull q l 1 + sameFull l 1 2 - (ent (1-q)-ent (l-q)-ent (1-l)+ent (l-l)) +
       fullPair q l 1 q l 1 + fullPair q l 1 l 1 2 +
       fullPair l 1 2 q l 1 + fullPair l 1 2 l 1 2) := by rfl
  rw [he]
  norm_num [archCost,fullPair,sameFull,same,contact,lengthAt,min_def,max_def,orderSquare]
  ring

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.ratios
#print axioms Erdos137.Mixed.cost_split
