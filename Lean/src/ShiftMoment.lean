import ShiftBase
import ShiftCombine

namespace Erdos137.Shift
open Real Filter Topology
noncomputable section

def avg (M : ℝ) (f : ℝ → ℝ) (A : ℝ) :=
  if M = 1 then f A else (f (M*A) - f A)/(M-1)

def batch (M A B : ℝ) (f : ℝ → ℝ) :=
  avg M f A - avg M f B - f (A-B)

def logMoment (M A B X : ℝ) := batch M A B (fun t => baseB (t*X))
def rankMoment (M A B X : ℝ) := batch M A B (fun t => t*baseR (t*X))
def offset (M A B : ℝ) := if M = 1 then log B + log (A-B) - log A else log (A-B)
def mass (M A B : ℝ) := slopeMass A B + M*(A-B)*log M/(M-1)

lemma batch_limit {M A B : ℝ} (hm : 0 < M) (hb : 0 < B) (ha : B < A)
    {g : ℝ → ℝ → ℝ} (h : ∀ t, 0 < t → Tendsto (fun X => g X t) atTop (𝓝 0)) :
    Tendsto (fun X => batch M A B (g X)) atTop (𝓝 0) := by
  have aux (t : ℝ) (ht : 0 < t) : Tendsto (fun X => avg M (g X) t) atTop (𝓝 0) := by
    unfold avg
    by_cases he : M = 1
    · simpa only [he,ite_true] using h t ht
    simp only [ite_eq_right he]
    simpa using ((h _ (mul_pos hm ht)).sub (h t ht)).div_const (M-1)
  simpa only [batch,sub_zero] using ((aux A (hb.trans ha)).sub (aux B hb)).sub (h _ (sub_pos.mpr ha))

def bRem (X t : ℝ) := baseB (t*X) - t*X + (log (2*π) + log t + log X)/2
def rRem (X t : ℝ) := t*(baseR (t*X) - log t - log X - (eulerMascheroniConstant-1))

lemma bRem_lim (t : ℝ) (ht : 0 < t) : Tendsto (fun X => bRem X t) atTop (𝓝 0) := by
  refine (baseB_limit.comp (tendsto_id.const_mul_atTop ht)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp only [Function.comp_apply,id_eq,Real.log_mul ht.ne' hx.ne',bRem,add_assoc]

lemma rRem_lim (t : ℝ) (ht : 0 < t) : Tendsto (fun X => rRem X t) atTop (𝓝 0) := by
  have h := ((baseR_limit.comp (tendsto_id.const_mul_atTop ht)).sub_const
    (eulerMascheroniConstant-1)).const_mul t
  rw [sub_self,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp only [Function.comp_apply,id_eq,Real.log_mul ht.ne' hx.ne',rRem,sub_add_eq_sub_sub]

lemma batch_B {M A B : ℝ} (hm : 0 < M) (hb : 0 < B) (ha : B < A) (X : ℝ) :
    batch M A B (bRem X) = logMoment M A B X - (log (2*π)+offset M A B+log X)/2 := by
  unfold logMoment batch avg offset bRem
  split
  next h => ring
  next h =>
    rw [Real.log_mul hm.ne' (hb.trans ha).ne',Real.log_mul hm.ne' hb.ne']
    field_simp [sub_ne_zero.mpr h]
    ring

lemma batch_R {M A B : ℝ} (hm : 0 < M) (hb : 0 < B) (ha : B < A) (X : ℝ) :
    batch M A B (rRem X) = rankMoment M A B X - mass M A B := by
  unfold rankMoment batch avg mass slopeMass entropy rRem
  split
  next h => rw [h,sub_self,div_zero]; ring
  next h =>
    rw [Real.log_mul hm.ne' (hb.trans ha).ne',Real.log_mul hm.ne' hb.ne']
    field_simp [sub_ne_zero.mpr h]
    ring

theorem logMoment_lim {M A B : ℝ} (hm : 0 < M) (hb : 0 < B) (ha : B < A) :
    Tendsto (fun X => logMoment M A B X - (log (2*π)+offset M A B+log X)/2)
      atTop (𝓝 0) := by
  simp_rw [← batch_B hm hb ha]
  exact batch_limit hm hb ha bRem_lim

theorem rankMoment_lim {M A B : ℝ} (hm : 0 < M) (hb : 0 < B) (ha : B < A) :
    Tendsto (rankMoment M A B) atTop (𝓝 (mass M A B)) := by
  have h := (batch_limit hm hb ha rRem_lim).add_const (mass M A B)
  simpa only [batch_R hm hb ha,sub_add_cancel,zero_add] using h

end
end Erdos137.Shift
#print axioms Erdos137.Shift.logMoment_lim
#print axioms Erdos137.Shift.rankMoment_lim
