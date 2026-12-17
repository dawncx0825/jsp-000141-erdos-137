import ScalarKernel
import ScalarTransfer
import ScalarDet

/- Exact discounted local determinant prices, computed on the same
minors as the kernel theorem. Each contact enters once. -/
namespace Erdos137.Scalar
open Matrix Finset Real
noncomputable section

theorem count_offsets (n : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ range n, ∑ i : Active n h, f i.val.val) =
      ∑ i ∈ range (n+1), (i:ℝ)*f i := by
  have he (h : ℕ) :
      (∑ i : Active n h, f i.val.val) =
        ∑ i ∈ range (n+1), if h < i then f i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range,← sum_filter]
    exact (sum_subtype (p:=fun i : Fin (n+1) => h < i.val)
      (univ.filter (fun i : Fin (n+1) => h < i.val)) (by simp) (fun i => f i.val)).symm
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hs : (range n).filter (fun h => h < i) = range i := by
    ext h
    simp only [mem_filter,mem_range]
    have := mem_range.mp hi
    omega
  rw [← sum_filter,hs,sum_const,card_range,nsmul_eq_mul]

variable {K : Type*} [NormedField K]

def price (x : K) : ℝ := -log ‖x‖

theorem price_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    price (x*y) = price x + price y := by
  rw [price,price,price,norm_mul,log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add]

theorem price_pow (x : K) (m : ℕ) : price (x^m) = m*price x := by
  rw [price,price,norm_pow,log_pow,mul_neg]

theorem minor_price (n h : ℕ) {a c d : K} (ha : a ≠ 0) (hd : d ≠ 0) :
    price (layer n h a c d).det =
      ∑ i : Active n h, ((i.val.val:ℝ)*price a +
        ((n:ℝ)-i.val.val)*(price (a*d)-price a)) := by
  rw [layer_det,price,norm_prod,log_prod,← sum_neg_distrib]
  · refine sum_congr rfl fun i _ => ?_
    change price (a^i.val.val*d^(n-i.val.val)) = _
    rw [price_mul (pow_ne_zero _ ha) (pow_ne_zero _ hd),price_pow,price_pow,
      Nat.cast_sub (Nat.le_of_lt_succ i.val.isLt),price_mul ha hd,add_sub_cancel_left]
  · exact fun i _ => norm_ne_zero_iff.mpr
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd))

theorem price_step (n : ℕ) {a c d : K} (ha : a ≠ 0) (hd : d ≠ 0) :
    (∑ h ∈ range n, price (layer n h a c d).det) =
      index n*(price a-price (a*d)/2)+((n:ℝ)+1)*(n/2:ℝ)^2*price (a*d) := by
  simp_rw [minor_price n _ ha hd]
  rw [count_offsets n (fun i => (i:ℝ)*price a+((n:ℝ)-i)*(price (a*d)-price a))]
  exact pivot_step n _ _

theorem price_total {ι : Type*} (n : ℕ) (s : Finset ι)
    (w : ι → ℝ) (a c d : ι → K) (ha : ∀ j, a j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (T : ℝ) :
    let C := ∑ j ∈ s, w j*price (a j*d j)
    let V := ∑ j ∈ s, w j*price (a j)
    (∑ j ∈ s, w j*(∑ h ∈ range n, price (layer n h (a j) (c j) (d j)).det)) +
      (n+1)*(T-(n/2:ℝ)^2*C) =
      index n*(V-C/2)+(n+1)*T := by
  dsimp only
  have h := lifted_pivots n s w (fun j => price (a j)) (fun j => price (a j*d j)) T
  dsimp only at h
  simp_rw [pivot_step] at h
  simp_rw [fun j => price_step (c:=c j) n (ha j) (hd j)]
  exact h

end
end Erdos137.Scalar
