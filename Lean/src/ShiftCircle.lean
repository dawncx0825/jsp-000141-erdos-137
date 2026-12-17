import ShiftCoeff

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate
noncomputable section

local notation "𝕋" => AddCircle (1:ℝ)
local instance one_pos_fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def VC : C(𝕋,ℂ) :=
  ⟨AddCircle.liftIco 1 0 (fun x => (V x : ℂ)),
    AddCircle.liftIco_zero_continuous (by simp)
      (Complex.continuous_ofReal.comp_continuousOn
        (by simpa only [uIcc_of_le zero_le_one] using V_cont))⟩

lemma VC_coeff (n : ℤ) :
    fourierCoeff VC n = ∫ x in (0:ℝ)..1, fourier (-n) (x : 𝕋) * (V x : ℂ) := by
  change fourierCoeff (AddCircle.liftIco 1 0 (fun x => (V x : ℂ))) n = _
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,div_one,one_smul]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
  rw [smul_eq_mul,AddCircle.liftIco_coe_apply (by simpa using Ioo_subset_Ico_self hx)]

lemma wave (k : ℕ) (x : ℝ) :
    fourier (k:ℤ) (x : 𝕋) =
      (cos (freq k*x):ℂ) + (sin (freq k*x):ℂ) * Complex.I := by
  rw [fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_natCast]
  rw [show 2 * (π:ℂ) * Complex.I * k * x = ((freq k*x:ℝ):ℂ) * Complex.I by
    unfold freq; push_cast; ring]
  rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma VC_eval_aux {k : ℕ} (hk : 0 < k) {n : ℤ} (z : ℂ)
    (hw : ∀ x : ℝ, fourier (-n) (x : 𝕋) =
      (cos (freq k*x):ℂ) + (sin (freq k*x):ℂ) * z) :
    fourierCoeff VC n = ((log k / freq k ^ 2:ℝ):ℂ) := by
  have he (x : ℝ) : fourier (-n) (x : 𝕋) * (V x : ℂ) =
      ((V x * cos (freq k*x):ℝ):ℂ) + ((V x * sin (freq k*x):ℝ):ℂ) * z := by
    rw [hw,Complex.ofReal_mul,Complex.ofReal_mul]; ring
  rw [VC_coeff]
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,V_cos hk,V_sin hk]
  · simp
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (V_cont.mul (by fun_prop : ContinuousOn (fun x => cos (freq k*x)) (uIcc 0 1)))).intervalIntegrable
  · exact ((Complex.continuous_ofReal.comp_continuousOn
      (V_cont.mul (by fun_prop : ContinuousOn (fun x => sin (freq k*x)) (uIcc 0 1)))).mul
        (continuousOn_const (c:=z))).intervalIntegrable

lemma VC_pos {k : ℕ} (hk : 0 < k) :
    fourierCoeff VC (k:ℤ) = ((log k / freq k ^ 2:ℝ):ℂ) := by
  apply VC_eval_aux hk (-Complex.I)
  intro x
  rw [fourier_neg,wave,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]

lemma VC_neg {k : ℕ} (hk : 0 < k) :
    fourierCoeff VC (-(k:ℤ)) = ((log k / freq k ^ 2:ℝ):ℂ) :=
  VC_eval_aux hk Complex.I (fun x => by rw [neg_neg,wave])

end
end Erdos137.Shift
#print axioms Erdos137.Shift.VC_pos
#print axioms Erdos137.Shift.VC_neg
