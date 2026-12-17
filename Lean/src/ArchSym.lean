import ArchEndpoint

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def gammaZero := Real.eulerMascheroniConstant + log (2*π)
def endpoint (a b : ℝ) :=
  logPart (min a b)/2 + (logPart |b-a| - logPart (a+b))/4 - gammaZero * min a b /2

lemma costEnd_sym {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    (costEnd a b + costEnd b a)/2 = endpoint a b := by
  have h (x : ℝ) : logPart (x+x) = 2*logPart x + (2*x)*log 2 := by
    rw [← two_mul,logPart_mul (by norm_num : (0:ℝ) < 2)]
  unfold costEnd endpoint halfConst gammaZero
  dsimp only
  rw [Real.log_mul (by norm_num) pi_ne_zero]
  rcases le_total a b with he|he
  · rw [min_eq_left he,min_eq_right he,sub_self,abs_of_nonneg (sub_nonneg.mpr he),h a,
      add_comm b a,show logPart 0 = 0 by simp [logPart]]
    ring
  rw [min_eq_right he,min_eq_left he,sub_self,abs_of_nonpos (sub_nonpos.mpr he),
    neg_sub,h b,show logPart 0 = 0 by simp [logPart]]
  ring

lemma wave_neg {a : ℝ} (ha : 0 < a) (t : ℝ) :
    wave a 0 (-t) = conj (wave a 0 t) := by
  have he : vertical (-t) = conj (vertical t) := by
    norm_num [vertical,Complex.conj_I,map_ofNat]
  simp only [wave,Complex.ofReal_zero,add_zero,Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr ha.ne'),← Complex.ofReal_log ha.le,he,map_div₀,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal]

def weighted (a b t : ℝ) := multiplier t * wave a 0 t * conj (wave b 0 t)

lemma weighted_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    weighted a b t = (oneSide a b t + oneSide b a (-t))/2 := by
  rw [weighted,multiplier,reflect_vertical,oneSide,oneSide,pair,pair,wave_neg ha,wave_neg hb,
    starRingEnd_self_apply]
  ring

theorem weighted_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (weighted a b) :=
  (((oneSide_int ha hb).add (oneSide_int hb ha).comp_neg).div_const 2).congr
    (Eventually.of_forall fun t => (weighted_eq ha hb t).symm)

theorem weighted_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, weighted a b t) = (endpoint a b:ℂ) := by
  simp_rw [weighted_eq ha hb]
  rw [integral_div,integral_add (oneSide_int ha hb) (oneSide_int hb ha).comp_neg,
    integral_neg_eq_self,oneSide_value ha hb,oneSide_value hb ha,← costEnd_sym ha hb]
  push_cast
  rfl

end
end Erdos137.Trace
#print axioms Erdos137.Trace.weighted_value
