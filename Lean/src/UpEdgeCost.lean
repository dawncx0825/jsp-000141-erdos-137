import UpEdges

namespace Erdos137.Up.Padding
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Real Filter
open scoped Topology Classical
noncomputable section

variable {β : Type} {f : Filter β} (d : β → Padding) (R : β → ℝ)

theorem rate_limit (hz : Tendsto (fun a => (d a).z) f (𝓝 1))
    (hr : Tendsto (fun a => (1-(d a).z)*R a) f (𝓝 0)) :
    Tendsto (fun a => (d a).edgeRate (R a)) f (𝓝 0) := by
  have h : Tendsto (fun a => 1-(d a).z) f (𝓝 0) := by simpa using hz.const_sub 1
  have h₁ := (Real.continuous_mul_log.tendsto 0).comp h
  have h₂ := (Real.continuous_mul_log.tendsto 1).comp hz
  simp only [edgeRate_eq]
  simpa only [Function.comp_def,log_one,zero_mul,mul_zero,sub_zero,zero_div,add_zero] using
    ((((h.mul_const (1-eulerMascheroniConstant)).sub h₁).sub h₂).div_const 2).add hr

variable {E : Type} [Field E] [NumberField E] {X : Type} [Finite X] {A : Env X}
  (p : Padding) (w : Win E A) (B : Band) (H : ℝ)

def extra : Test E A := Test.win w (p.left B) H + Test.win w (p.right B) H

theorem extra_pure (hd : w.d = 1) (ht : w.tau = 0) : (p.extra w B H).Pure := by
  simp [extra,Test.Pure,hd,ht]

theorem extra_fee : (p.extra w B H).fee =
    w.cut.I.mass * (1/(p.z*B.lo) + 1/B.hi) * p.edgeRate w.rms := by
  simp only [extra,map_add,Test.win,Test.fee_run,Cmd.fee,(p.ratios B).1,(p.ratios B).2]
  rw [← add_mul,← mul_add,p.widths]
  unfold edgeRate
  ring

theorem scale_extra {κ : ℝ} (hk : 0 < κ) :
    κ * (p.extra w (B.scale κ hk) H).fee = (p.extra w B H).fee := by
  rw [extra_fee,extra_fee,Band.lo_scale,Band.hi_scale,
    show 1/(p.z*(κ*B.lo))+1/(κ*B.hi) = (1/(p.z*B.lo)+1/B.hi)/κ by
      field_simp [p.pos.ne',B.pos.ne',B.hi_pos.ne']]
  field_simp

theorem extra_limit (hz : Tendsto (fun a => (d a).z) f (𝓝 1))
    (hr : Tendsto (fun a => (1-(d a).z)*R a) f (𝓝 0)) :
    Tendsto (fun a => (1/((d a).z*B.lo)+1/B.hi) * (d a).edgeRate (R a)) f (𝓝 0) := by
  have h := ((hz.mul_const B.lo).inv₀ (by simpa using B.pos.ne')).add_const (1/B.hi)
  simpa only [one_div,mul_zero] using h.mul (rate_limit d R hz hr)

end
end Erdos137.Up.Padding
#print axioms Erdos137.Up.Padding.extra_pure
#print axioms Erdos137.Up.Padding.scale_extra
#print axioms Erdos137.Up.Padding.extra_limit
