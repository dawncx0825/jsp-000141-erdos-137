import Erdos137.MidProduct
import Erdos137.MidCost
import Erdos137.LongGain
import Erdos137.FiberSum

namespace Erdos137.Beal
open Real Finset
noncomputable section

def midBenefit (m : ℕ) (q : ℝ) (i : ℕ) :=
  gain q (2*q) - 2*q*(log (normSq m ((m:ℝ)-i))/2)

theorem midIdentity (m i : ℕ) (q : ℝ) (hm : 0 < (m:ℝ))
    (hq : 0 < q) (hu : q ≤ 1/24) :
    midBenefit m q i = q*(2+log (9 / (256*q^2*normSq m ((m:ℝ)-i)))) := by
  let x := normSq m ((m:ℝ)-i)
  have hp : 0 < x := by unfold x normSq; positivity
  have e : 9/(256*q^2*x) = (3/(16*q))^2/x := by field_simp; ring
  change gain q (2*q) - 2*q*(log x/2) = q*(2+log (9/(256*q^2*x)))
  rw [e, log_div (by positivity) hp.ne', log_pow, Nat.cast_ofNat, gainTwice q hq (by linarith)]
  ring

theorem midUpper (m i : ℕ) (d q : ℝ) (hm : 0 < (m:ℝ)) (hd : 0 < d)
    (hq : 0 < q) (hu : q ≤ 1/24) (he : q = 1/(4*d)) :
    midBenefit m q i ≤ q*(2.82+(d^2/m-1)) := by
  rw [midIdentity m i q hm hq hu]
  apply mul_le_mul_of_nonneg_left _ hq.le
  apply le_trans _ (midCap m d q hm hd hq hu he)
  have hn : (m:ℝ)/4 ≤ normSq m ((m:ℝ)-i) := by
    unfold normSq
    exact le_add_of_nonneg_right (by positivity)
  have hp : 0 < normSq m ((m:ℝ)-i) := lt_of_lt_of_le (by positivity) hn
  gcongr

theorem midLower (m d e w : ℕ) (hm : 34 ≤ m) (hv : verified m d e w)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1/24) (he : q = 1/(4*d)) :
    q*(2*((m+1:ℕ):ℝ)+e*0.693) ≤ ∑ i ∈ range (m+1), midBenefit m q i := by
  have hd := hv.1
  have ht := hv.2.2.1
  rw [bulk_eq] at ht
  have hl := midProduct m d e (by omega) (by omega) ht
  have hp : 0 < (m:ℝ) := by positivity
  have heq (i : ℕ) : midBenefit m q i = q*(2+log (9*(m:ℝ)*d^2/(denTerm m i:ℝ))) := by
    rw [midIdentity m i q hp hq hu, denCast, he]
    congr 3
    unfold normSq
    have hp' : 0 < (m:ℝ)^2+4*((m:ℝ)-2*i)^2 := by positivity
    field_simp
    <;> ring
  simp only [heq, ← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hq.le
  linarith

end
end Erdos137.Beal
