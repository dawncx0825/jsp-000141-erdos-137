import TraceArithmetic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Erdos137.Relative
open Real MeasureTheory
noncomputable section

def traceWidth (j : ℕ) : ℝ := 1/(j:ℝ)-1/((j:ℝ)+1)

theorem carry_slice (j : ℕ) {x : ℝ} (h : x ∈ Set.Ico (j:ℝ) (j+1)) :
    Trace.carry x = j%9 := by
  rw [Trace.carry,Nat.floor_eq_iff (Nat.cast_nonneg j |>.trans h.1) |>.mpr h]

/-- Endpoints have measure zero. On the interior of each unit interval
the integer carry is constant, independently of the weight. -/
theorem carry_integral {X : ℕ} (hX : 1 ≤ X) (f : ℕ → ℝ) (w G : ℝ → ℝ)
    (hw : ∀ x, 0 < x → ContinuousAt w x)
    (hG : ∀ x, 0 < x → HasDerivAt G (w x) x) :
    (∫ u in (1:ℝ)..(X:ℝ), f (Trace.carry u)*w u) =
      ∑ j ∈ Finset.Ico 1 X, f (j%9)*(G ((j:ℝ)+1)-G j) := by
  have hk (j : ℕ) (hj : j ∈ Finset.Ico 1 X) (x : ℝ)
      (hx : x ∈ Set.uIcc (j:ℝ) ((j+1:ℕ):ℝ)) : 0 < x := by
    rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
    exact lt_of_lt_of_le (by exact_mod_cast (Finset.mem_Ico.mp hj).1 : 0 < (j:ℝ)) hx.1
  have hint (j : ℕ) (hj : j ∈ Finset.Ico 1 X) :
      IntervalIntegrable w volume (j:ℝ) ((j+1:ℕ):ℝ) :=
    ContinuousOn.intervalIntegrable (fun x hx => (hw x (hk j hj x hx)).continuousWithinAt)
  have he (j : ℕ) :
      Set.EqOn (fun u => f (Trace.carry u)*w u) (fun u => f (j%9)*w u)
        (Set.uIoo (j:ℝ) ((j+1:ℕ):ℝ)) := by
    rw [Set.uIoo_of_le (by push_cast; linarith)]
    intro x hx
    dsimp only
    rw [carry_slice j ⟨hx.1.le,by simpa using hx.2⟩]
  have hf (j : ℕ) (hj : j ∈ Finset.Ico 1 X) :
      IntervalIntegrable (fun u => f (Trace.carry u)*w u) volume (j:ℝ) ((j+1:ℕ):ℝ) :=
    (intervalIntegrable_congr_uIoo (he j)).mpr ((hint j hj).const_mul _)
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=fun i => (i:ℝ)) hX (fun j hj => hf j (Finset.mem_Ico.mpr hj))
  rw [Nat.cast_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_congr_uIoo (he j),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hG x (hk j hj x hx)) (hint j hj)]
  simp only [Nat.cast_add,Nat.cast_one]

theorem carry_weight {X : ℕ} (hX : 1 ≤ X) (f : ℕ → ℝ) :
    (∫ u in (1:ℝ)..(X:ℝ), f (Trace.carry u)/u^2) =
      ∑ j ∈ Finset.Ico 1 X, f (j%9)*traceWidth j := by
  simp_rw [div_eq_mul_inv]
  rw [carry_integral hX f (fun u => (u^2)⁻¹) (fun u => -u⁻¹)]
  · simp only [traceWidth,one_div,neg_sub_neg]
  · exact fun x hx => (continuousAt_id.pow 2).inv₀ (by exact pow_ne_zero 2 hx.ne')
  · intro x hx
    have h := (hasDerivAt_inv hx.ne').neg
    rw [neg_neg] at h
    exact h

theorem traceRank {X : ℕ} (hX : 1 ≤ X) :
    (∫ u in (1:ℝ)..(X:ℝ), (Trace.carry u:ℝ)/u^2) =
      ∑ j ∈ Finset.Ico 1 X, ((j%9:ℕ):ℝ)*traceWidth j :=
  carry_weight hX (fun a => a)

theorem traceSquare {X : ℕ} (hX : 1 ≤ X) :
    (∫ u in (1:ℝ)..(X:ℝ), (Trace.carry u:ℝ)^2/u^2) =
      ∑ j ∈ Finset.Ico 1 X, ((j%9:ℕ):ℝ)^2*traceWidth j :=
  carry_weight hX (fun a => (a:ℝ)^2)

theorem traceLog {X : ℕ} (hX : 1 ≤ X) :
    (∫ u in (1:ℝ)..(X:ℝ), (Trace.carry u:ℝ)/u) =
      ∑ j ∈ Finset.Ico 1 X, ((j%9:ℕ):ℝ)*(log ((j:ℝ)+1)-log j) := by
  simp_rw [div_eq_mul_inv]
  exact carry_integral hX (fun a => a) (fun u => u⁻¹) log
    (fun _ hx => continuousAt_id.inv₀ hx.ne') (fun _ hx => hasDerivAt_log hx.ne')

end
end Erdos137.Relative
#print axioms Erdos137.Relative.traceRank
#print axioms Erdos137.Relative.traceSquare
#print axioms Erdos137.Relative.traceLog
