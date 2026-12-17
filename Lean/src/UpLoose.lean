import GeomGroups
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Erdos137.Up
open Filter Real
open scoped Topology
noncomputable section

def loose (N : ℕ) (Y : ℝ) :=
  let L := Real.log (Y+2)
  Real.log (Y+1) + (N:ℝ)^3/L + (1+L)^N/(Y+1)^2

theorem loose_limit (N : ℕ) :
    Tendsto (fun Y : ℝ => loose N Y - log Y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y : ℝ => (1:ℝ)/Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun Y : ℝ => (1:ℝ)/(Y+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hl : Tendsto (fun Y : ℝ => log (Y+2)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have hn : Tendsto (fun Y : ℝ => (N:ℝ)^3/log (Y+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hs : Tendsto (fun Y : ℝ => 1 + log (Y+2)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hl
  have hu := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hs).mul_const (exp 1)
  have hv := hu.mul (h2.add (h2.pow 2))
  have ht := (((h1.const_add 1).log (by norm_num)).add hn).add hv
  simp only [zero_mul,add_zero,log_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
  simp only [Function.comp_apply,loose]
  rw [show (1:ℝ)+1/Y = (Y+1)/Y by field_simp,Real.log_div (by positivity) hY.ne',
    Real.exp_neg,exp_add,exp_log (by positivity : 0 < Y + 2)]
  field_simp
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.loose_limit
