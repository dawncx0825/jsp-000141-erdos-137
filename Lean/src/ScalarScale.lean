import ScalarPairCost
import ScalarFiberSize

/- Normalization across clusters and all requested scalar lines.
The factor e comes from the sum of the actual cluster cardinalities. -/
namespace Erdos137.Scalar.Sink
open Real Finset Filter Topology Erdos137.Relative
noncomputable section

def tailScale (r d X : ℕ) (B : ℝ) (M : ℕ) :=
  (1+4*(r:ℝ)*d) * (120*B^2*Fintype.card (Bool × Cell X)*log X/((M:ℝ)-1))

theorem tailScale_limit (r d X : ℕ) (B : ℝ) :
    Tendsto (tailScale r d X B) atTop (𝓝 0) := by
  have h : Tendsto (fun M : ℕ => (M:ℝ)-1) atTop atTop :=
    by simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  unfold tailScale
  simpa using ((tendsto_const_nhds (x:=(120*B^2*Fintype.card (Bool × Cell X)*log X))).div_atTop h).const_mul
    (1+4*(r:ℝ)*d)

theorem one_scale (n r d X M j Z : ℕ) (B : ℝ)
    (hn : 0 < n) (hx : 1 ≤ X) (hm : 1 < M) (hj : j ≤ 2*d) (hz : (Z:ℝ) ≤ B*n) :
    (((1+r*(2*j))*(n+1) : ℕ) : ℝ) *
      ((j:ℝ)*(20*(Z:ℝ)^2*Fintype.card (Bool × Cell X)*log X/((M:ℝ)-1))) ≤
      (j:ℝ)*(tailScale r d X B M*index n) := by
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast hx)
  have hd : 0 < (M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hm)
  have h' : (j:ℝ) ≤ 2*d := by exact_mod_cast hj
  have hq : 1+(r:ℝ)*(2*j) ≤ 1+4*(r:ℝ)*d := by
    linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) r)]
  have hp : ((n:ℝ)+1)*Z^2 ≤ 6*index n*B^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Z) hz 2)
      (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
    rw [mul_pow,mul_comm (B^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (trace_lt hn).le (sq_nonneg _)
  push_cast
  let c := (j:ℝ)*20*Fintype.card (Bool × Cell X)*log X/((M:ℝ)-1)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ = (1+(r:ℝ)*(2*j))*(((n:ℝ)+1)*Z^2)*c := by unfold c; ring
    _ ≤ (1+4*(r:ℝ)*d)*(6*index n*B^2)*c :=
      mul_le_mul_of_nonneg_right (mul_le_mul hq hp (by positivity) (by positivity)) hc
    _ = _ := by unfold c tailScale; ring

theorem sum_scale {I : Type} [Fintype I] (n r d X M e Z : ℕ) (B : ℝ)
    (hn : 0 < n) (hx : 1 ≤ X) (hm : 1 < M) (hz : (Z:ℝ) ≤ B*n)
    (j : I → ℕ) (ht : ∑ i, j i = e) (hj : ∀ i, j i ≤ 2*d)
    (fee : I → ℕ → ℝ)
    (hb : ∀ i l, l < (1+r*(2*j i))*(n+1) → fee i l ≤
      (j i:ℝ)*(20*(Z:ℝ)^2*Fintype.card (Bool × Cell X)*log X/((M:ℝ)-1))) :
    (∑ i, ∑ l ∈ range ((1+r*(2*j i))*(n+1)), fee i l) ≤
      e*(tailScale r d X B M*index n) := by
  rw [← ht,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum (fun l hl => hb i l (mem_range.mp hl))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact one_scale n r d X M (j i) Z B hn hx hm (hj i) hz

end
end Erdos137.Scalar.Sink
