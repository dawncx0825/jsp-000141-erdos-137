import RelativeProfile
import OAI.NumberTheory.Beal.JetBounds.Folding
import JSP300.StabilityGain
import JSP300.StabilityInactive

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Profile
open Real Set MeasureTheory

def band : Band := ⟨√3/8,√3,by positivity,by linarith [Score.root_bounds.1]⟩

theorem length : band.len = log 8 := by
  rw [Band.len]
  congr 1
  change √3/(√3/8) = (8:ℝ)
  field_simp

theorem width : band.width = 7/√3 := by
  rw [Band.width]
  change 1/(√3/8) - 1/√3 = 7/√3
  ring

theorem theta : Spectral.theta band + (1-eulerMascheroniConstant)/14 = Score.theta := by
  unfold Spectral.theta Score.theta
  dsimp [band]
  rw [show √3/(√3/8) = (8:ℝ) by field_simp,show (8:ℝ)-1 = 7 by norm_num,
    Real.log_div (by norm_num : (8:ℝ)≠0) (by norm_num : (7:ℝ)≠0)]
  ring

theorem theta_lt : Spectral.theta band < Score.theta := by
  linarith [theta, Real.eulerMascheroniConstant_lt_two_thirds]

theorem integrate (D : Band) (g : ℝ → ℝ) :
    (∫ u in D, g u ∂logHaar) = ∫ u in D.lo..D.hi, g u / u := by
  have hpos : Ioc D.lo D.hi ⊆ Ioi (0:ℝ) := fun _ h => D.pos.trans h.1
  rw [Band.coe_eq,Measure.restrict_congr_set Ico_ae_eq_Icc,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    logHaar_withDensity,intervalIntegral.integral_of_le D.lt.le,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (f:=fun r : ℝ => ENNReal.ofReal r⁻¹)
      (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left hpos]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (D.pos.trans hu.1).le),smul_eq_mul,
    div_eq_mul_inv,mul_comm]

theorem psi (f : Spectral.Flag) :
    f.psi band = Stability.psi f.c f.d f.w := by
  have hc : IntegrableOn (fun _ => f.w) band logHaar :=
    integrableOn_const band.logHaar_lt_top.ne
  have he := integrate band (fun u => density f u + f.w)
  rw [integral_add (density_integrable f band) hc,setIntegral_const,
    band.logHaar_real,length,smul_eq_mul] at he
  rw [Stability.psi,eq_sub_iff_add_eq]
  change (∫ u in band, density f u ∂logHaar) + log 8 * f.w =
    ∫ u in band.lo..band.hi, Stability.integrand f.c f.d f.w u
  rw [he]
  apply intervalIntegral.integral_congr
  intro u _
  unfold density Stability.integrand
  dsimp only
  rw [← min_add_add_right,← min_add_add_right,sub_add_cancel,← two_mul,add_comm (f.d / u)]

theorem local_score (f : Spectral.Flag) (p m : ℕ) (hm : 2 ≤ m) (l : ℝ) (hl : 0 < l)
    (hc : f.c = Stability.cp p m*l) (hd : f.d = Stability.dp p m*l)
    (hw : f.w = Stability.wt p m*l) :
    f.psi band - f.w * log 2 = Score.localGain p m*l := by
  rw [psi,hc,hd,hw]
  exact Stability.local_score p m hm l hl

theorem inactive (f : Spectral.Flag) (hc : f.c = 0) (hw : f.w = 0) :
    f.psi band - f.w * log 2 = 7/√3*min 0 f.d := by
  rw [psi,hc,hw,zero_mul,sub_zero,Stability.inactive_score]

end Erdos364.Relative
