import TraceIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Trace
open MeasureTheory Real Set
noncomputable section

def floorWeight (u : ℝ) := (⌊u⌋₊:ℝ)/u^2

lemma posOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi (0:ℝ) := fun _ hx => (lt_min ha hb).trans_le hx.1

lemma floorInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable floorWeight volume a b := by
  have h : IntervalIntegrable (fun u : ℝ => (⌊u⌋₊:ℝ)) volume a b := by
    have hi := rawFloorLocal.integrableOn_compact_subset (posOn ha hb) isCompact_uIcc
    simpa [rawFloor] using hi.re.intervalIntegrable
  unfold floorWeight
  simp only [div_eq_mul_inv]
  exact h.mul_continuousOn ((continuousOn_id.pow 2).inv₀
    (fun x hx => pow_ne_zero 2 (show 0 < x from posOn ha hb hx).ne'))

lemma carryInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u => (carry u:ℝ)) volume a b := by
  have hi := localF.integrableOn_compact_subset (posOn ha hb) isCompact_uIcc
  simpa [traceF_eq] using hi.re.intervalIntegrable

lemma rank_identity {X : ℝ} (hX : 9 ≤ X) :
    (∫ u in (1:ℝ)..X, (carry u:ℝ)/u^2) = ∫ u in X/9..X, floorWeight u := by
  have hp : 0 < X := by linarith
  have h0 : ∫ u in (1/9:ℝ)..1, floorWeight u = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g:=fun _ => (0:ℝ))]
    · simp
    rw [uIoo_of_le (by norm_num)]
    intro u hu
    simp [floorWeight,Nat.floor_eq_zero.mpr hu.2]
  have hc : IntervalIntegrable (fun u => (carry u:ℝ)/u^2) volume 1 X := by
    simp only [div_eq_mul_inv]
    exact (carryInt one_pos hp).mul_continuousOn ((continuousOn_id.pow 2).inv₀
      (fun x hx => pow_ne_zero 2 (show 0 < x from posOn one_pos hp hx).ne'))
  have he (u : ℝ) : (carry u:ℝ)/u^2 = floorWeight u - (1/9)*floorWeight (u/9) := by
    rw [carry_eq,floorWeight,floorWeight]
    ring
  have he' (u : ℝ) : (1/9)*floorWeight (u/9) = floorWeight u - (carry u:ℝ)/u^2 := by
    rw [he]; ring
  have hs : IntervalIntegrable (fun u => (1/9)*floorWeight (u/9)) volume 1 X := by
    simp_rw [he']
    exact (floorInt one_pos hp).sub hc
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (floorInt (by norm_num : (0:ℝ)<1/9) one_pos) (floorInt one_pos hp)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (floorInt (by norm_num : (0:ℝ)<1/9) (by positivity : 0<X/9)) (floorInt (by positivity) hp)
  simp_rw [he]
  rw [intervalIntegral.integral_sub (floorInt one_pos hp) hs,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div floorWeight (by norm_num),
    smul_eq_mul]
  linarith

theorem rank_bound {X : ℝ} (hX : 9 ≤ X) :
    (∫ u in (1:ℝ)..X, (carry u:ℝ)/u^2) ≤ log 9 := by
  have hp : 0 < X := by linarith
  have hq : 0 < X/9 := by positivity
  have hn (x : ℝ) (hx : x ∈ uIcc (X/9) X) : x ≠ 0 := (show 0 < x from posOn hq hp hx).ne'
  have hi : IntervalIntegrable (fun u => 1/u) volume (X/9) X :=
    (continuousOn_const.div continuousOn_id hn).intervalIntegrable
  rw [rank_identity hX]
  refine (intervalIntegral.integral_mono_on (by linarith) (floorInt hq hp) hi ?_).trans ?_
  · intro u hu
    have hu' := hq.trans_le hu.1
    rw [floorWeight]
    field_simp
    exact Nat.floor_le hu'.le
  rw [integral_one_div (fun h => hn _ h rfl),show X/(X/9) = 9 by field_simp]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.rank_bound
