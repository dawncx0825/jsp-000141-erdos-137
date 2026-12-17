import UpTensorGS
namespace Erdos137.Calibration
open NumberField Finset Matrix
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem unit_log (d : 𝓞 K) (hd : IsUnit d) :
    ∑ σ : K →+* ℂ, Real.log ‖σ d‖ = 0 := by
  have ht : ((Algebra.norm ℤ d).natAbs:ℝ) = 1 := by
    exact_mod_cast (Int.isUnit_iff_natAbs_eq.mp (hd.map (Algebra.norm ℤ)))
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (d:K))‖ = ((Algebra.norm ℤ d).natAbs:ℝ) := by
    rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  rw [Algebra.norm_eq_prod_embeddings,norm_prod,
    ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f (d:K)‖)
      (fun φ => ‖φ (d:K)‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply]),ht] at h
  rw [← Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (show (d:K) ≠ 0 from fun h => hd.ne_zero (RingOfIntegers.ext h)))),
      h,Real.log_one]
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.unit_log
