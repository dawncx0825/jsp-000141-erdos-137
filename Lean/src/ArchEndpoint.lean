import ArchTerms

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def halfConst := (Real.eulerMascheroniConstant + log π)/2

def oneSide (a b t : ℝ) := kernel (vertical t) * pair a b 0 t

def costEnd (a b : ℝ) :=
  let m := min a b
  logPart m + (logPart (a-m)-logPart (a+m))/2 - halfConst*m

lemma logPart_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    logPart (a*x) = a*logPart x + (a*x)*log a := by
  by_cases hx : x = 0
  · simp [hx,logPart]
  unfold logPart
  rw [Real.log_mul ha.ne' hx]
  ring

lemma costEnd_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b * costSum (min a b/a)) - halfConst * min a b -
      min a b * (1-log (min a b/a)) = costEnd a b := by
  have hp := lt_min ha hb
  unfold costEnd costSum
  dsimp only
  have h1 := logPart_mul ha (1-min a b/a)
  have h2 := logPart_mul ha (1+min a b/a)
  rw [show a*(1-min a b/a)=a-min a b by field_simp] at h1
  rw [show a*(1+min a b/a)=a+min a b by field_simp] at h2
  rw [h1,h2,Real.log_div hp.ne' ha.ne',show logPart (min a b) = min a b * log (min a b) by rfl]
  field_simp
  ring

lemma oneSide_eq (a b t : ℝ) :
    oneSide a b t = psiTotal a b t - (halfConst:ℂ)*pair a b 0 t - resolvent a b 0 t := by
  have hp := show 0 < (vertical t/2).re by rw [vertical_half_re]; norm_num
  simp only [oneSide,kernel,digamma_series hp,psiTotal,part,tsum_mul_right,tsum_div_const,
    halfConst,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_log pi_pos.le,
    Complex.ofReal_ofNat,resolvent,Complex.ofReal_zero,add_zero,inv_div]
  ring

lemma resolvent_zero_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (resolvent a b 0) := by
  apply ((pair_int ha hb le_rfl).norm.mul_const 2).mono' _
    (Eventually.of_forall (resolvent_bound le_rfl a b))
  have hc : Continuous (fun t => (vertical t + ((0:ℝ):ℂ))⁻¹) :=
    Continuous.inv₀ (by unfold vertical; fun_prop) (fun t => vertical_ne t le_rfl)
  unfold resolvent
  simp only [div_eq_mul_inv]
  exact (pair_int ha hb le_rfl).aestronglyMeasurable.mul hc.aestronglyMeasurable

theorem oneSide_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (oneSide a b) :=
  (((psiTotal_int ha hb).sub ((pair_int ha hb le_rfl).const_mul (halfConst:ℂ))).sub
    (resolvent_zero_int ha hb)).congr (Eventually.of_forall fun t => (oneSide_eq a b t).symm)

theorem oneSide_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, oneSide a b t) = (costEnd a b:ℂ) := by
  simp_rw [oneSide_eq]
  have h : Integrable (fun t => psiTotal a b t - (halfConst:ℂ)*pair a b 0 t) :=
    (psiTotal_int ha hb).sub ((pair_int ha hb le_rfl).const_mul _)
  rw [integral_sub h (resolvent_zero_int ha hb),
    integral_sub (psiTotal_int ha hb) ((pair_int ha hb le_rfl).const_mul (halfConst:ℂ)),
    integral_const_mul,psiTotal_value ha hb,pair_base ha hb,resolvent_zero ha hb,
    ← costEnd_eq ha hb]
  push_cast
  rfl

end
end Erdos137.Trace
#print axioms Erdos137.Trace.oneSide_value
