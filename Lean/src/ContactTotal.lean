import ContactPacket
import OAI.NumberTheory.Beal.WeightedSum
import LocalGlobal

/- Uses the weighted product formula from OpenAI's Beal formalization,
following the quadratic normalization in Erdos364, SpecDisc. -/
namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module
open OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem delta_total (hF : finrank ℚ F = 2) :
    Total (fun v : FinPlace E => deltaLocal F E v.resPrime)
      ((finrank F E:ℝ) * ((OAI.NumberTheory.ABC.logRootDiscriminant E - log 12/2)/2)) := by
  have hd : Total (fun v : FinPlace E => log (v.abv (discr E)))
      (-(finrank ℚ E * OAI.NumberTheory.ABC.logRootDiscriminant E)) := by
    rw [OAI.NumberTheory.ABC.logRootDiscriminant,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]
    simpa using total_log (discr E : E)
  have hb : Total (fun v : FinPlace E => log (v.abv 12)) (-log 12) := by
    have h := total_log (12:E)
    have hh (σ : E →+* ℂ) : ‖σ 12‖ = 12 := by rw [map_ofNat]; norm_num
    simp_rw [hh] at h
    rw [Finset.expect_const Finset.univ_nonempty] at h
    exact h
  have hg := (((hb.mul (finrank F E)).sub hd).div 4)
  rw [← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat] at hg
  convert hg.congr (g := fun v : FinPlace E => deltaLocal F E v.resPrime) ?_ using 1
  · ring
  · intro v
    have h12 : ‖(12:ℂ_[v.resPrime])‖ = v.abv 12 := by
      simpa [map_ofNat] using emb_norm v 1 (12:E)
    have hD : ‖(discr E:ℂ_[v.resPrime])‖ = v.abv (discr E) := by
      simpa using emb_norm v 1 (discr E:E)
    rw [deltaLocal,h12,hD]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.delta_total
