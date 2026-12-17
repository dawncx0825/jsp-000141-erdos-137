import UpRank
import GeomTrace

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField MeasureTheory
open scoped Classical
noncomputable section

theorem rank_le (T : JumpTest) {Y b : ℝ} (hy : 1 ≤ Y)
    (hb : 0 ≤ b) (h : ∀ u : ℝ, 0 < u → T.eval u ≤ b) :
    Pair.second 1 Y T.eval ≤ b := by
  have ht : IntervalIntegrable (fun u => T.eval u / u^2) volume 1 Y := by
    simpa only [mul_one] using T.int_weighted one_pos hy
      (intervalIntegrable_const (c := (1:ℝ)))
  have hp : ∀ u ∈ Set.uIcc (1:ℝ) Y, 0 < u := by
    rw [Set.uIcc_of_le hy]
    exact fun u hu => zero_lt_one.trans_le hu.1
  have hi : IntervalIntegrable (fun u : ℝ => (u^2)⁻¹) volume 1 Y :=
    ContinuousOn.intervalIntegrable (fun u hu =>
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hp u hu).ne')).continuousWithinAt)
  have hd (u : ℝ) (hu : u ∈ Set.uIcc 1 Y) :
      HasDerivAt (fun x : ℝ => -x⁻¹) ((u^2)⁻¹) u := by
    have h' := (hasDerivAt_inv (hp u hu).ne').neg
    rw [neg_neg] at h'
    exact h'
  refine (intervalIntegral.integral_mono_on hy ht (hi.const_mul b) ?_).trans ?_
  · intro u hu
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h u (zero_lt_one.trans_le hu.1)) (by positivity)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [inv_one,neg_sub_neg]
  exact mul_le_of_le_one_right hb (sub_le_self _ (by positivity))

variable {X M Z : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ)) (side : J → Bool)

def mass (Y : ℝ) (T : Price.Actual E) :=
  ∑ σ, Pair.second 1 Y (T σ).eval

theorem mass_le (hi : Function.Injective act)
    (ho : ∀ j, (orbit hm hf h).side (side j) = hζ.autToPow ℚ (act j))
    (p : Tag (Bool × Cell X) (J × Cell X)) (hp : Valid Z p) {Y : ℝ} (hy : 1 ≤ Y) :
    mass Y (galRow hζ hm h act Z p) ≤ (Fintype.card Gal(E/ℚ):ℝ)*(ceiling X*Z) := by
  refine (sum_le_sum (fun σ _ => rank_le _ hy (by positivity : 0 ≤ (ceiling X:ℝ)*Z)
    (fun _ hu => row_le hζ hm hf h act side hi ho p hp σ hu))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end
end Erdos137.Up
#print axioms Erdos137.Up.rank_le
#print axioms Erdos137.Up.mass_le
