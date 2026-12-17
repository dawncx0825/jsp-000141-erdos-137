import PriceDiscr
import PriceXi

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.ABC
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)

abbrev parameter (v : FinPlace E) := localParam hζ v.mathlib

omit [IsGalois ℚ E] in
theorem place_back (v : FinPlace E) : Relative.place v.mathlib = v :=
  FinitePlace.equivHeightOneSpectrum.apply_symm_apply v

include hm hg hu in
theorem parameter_depth (v : FinPlace E) : depth v.asIdeal (parameter hζ v) = 1 := by
  have hv := localParam_spec hζ hm hg hu v.mathlib
  rw [place_back] at hv
  have hz : localParam hζ v.mathlib ≠ 0 := fun h => by
    rw [h,map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  rw [v.intValuation_eq_exp_neg_multiplicity hz,WithZero.exp_inj] at hv
  unfold parameter depth
  omega

def rawInertia (v : FinPlace E) (w : 𝓞 E) (f : Gal(E/ℚ) → ℝ) : ℝ :=
  ∑ σ : inertia v.asIdeal, (depth v.asIdeal (σ.val • w - w) : ℝ) *
    log v.resPrime.val / (Nat.card (inertia v.asIdeal):ℝ) * f σ.val

theorem weightedAt (v : FinPlace E) (g : Gal(E/ℚ)) (f : Gal(E/ℚ) → ℝ) :
    (∑ h, sigmaFee v (parameter hζ v) g h * f h) =
      ∑ σ : inertia (Relative.place v.mathlib).asIdeal, inertiaFee hζ v.mathlib σ *
        f (σ.val*g) := by
  change _ = rawInertia (Relative.place v.mathlib) (parameter hζ v) (fun x => f (x*g))
  rw [place_back,rawInertia,inert_card]
  exact same_weighted v _ _ _

theorem sigma_total (v : FinPlace E) :
    (∑ h, ∑ g, sigmaFee v (parameter hζ v) g h) =
      Module.finrank ℚ E * deltaAt hζ v.mathlib := by
  have he (g : Gal(E/ℚ)) : (∑ h, sigmaFee v (parameter hζ v) g h) = deltaAt hζ v.mathlib := by
    simpa only [mul_one,deltaAt] using weightedAt hζ v g (fun _ => 1)
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

include hm hg hu in
theorem local_discr (v : FinPlace E) :
    -log (v.abv (discr E)) = Module.finrank ℚ E * deltaAt hζ v.mathlib := by
  have hd : Total (fun u : FinPlace E => -log (u.abv (discr E)))
      (Module.finrank ℚ E * logRootDiscriminant E) := by
    rw [logRootDiscriminant,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    simpa using (total_log (discr E : E)).neg
  apply total_unique_le v hd ((delta_total hζ hm hg hu).mul _)
  intro u
  obtain ⟨P,_⟩ := prisms E u.resPrime
  rw [← sigma_total]
  exact (discr_bound u P 0).trans (sum_le_sum fun h _ => sum_le_sum fun g _ =>
    same_bound u P (parameter_depth hζ hm hg hu u) 0 g h)

include hm hg hu in
theorem exact_same (v : FinPlace E) (P : Prism v.resPrime E) (s : ℕ) (g h : Gal(E/ℚ)) :
    exactFee v P s 0 g h = sigmaFee v (parameter hζ v) g h := by
  have hl (h g : Gal(E/ℚ)) := same_bound v P (parameter_depth hζ hm hg hu v) s g h
  have ht := discr_bound v P s
  rw [local_discr hζ hm hg hu,← sigma_total] at ht
  have he := le_antisymm (sum_le_sum fun h _ => sum_le_sum fun g _ => hl h g) ht
  have hg' := (sum_eq_sum_iff_of_le (fun h _ => sum_le_sum fun g _ => hl h g)).mp he h (mem_univ h)
  exact (sum_eq_sum_iff_of_le (fun g _ => hl h g)).mp hg' g (mem_univ g)

end
end Erdos137.Price
#print axioms Erdos137.Price.exact_same
