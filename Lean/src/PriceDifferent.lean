import OAI.NumberTheory.ABC.LogRootDiscriminant
import PriceHilbert
import PriceCommon
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Beal.WeightedSum

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative FractionalIdeal
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.ABC
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)

omit [IsGalois ℚ E] in
theorem frac_count (v : FinPlace E) {J : Ideal (𝓞 E)} (hj : J ≠ 0) :
    FractionalIdeal.count E v J = (multiplicity v.asIdeal J:ℤ) := by
  rw [count_coe E v hj]
  congr 1
  apply eq_of_forall_le_iff
  intro k
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hj) v.associates_irreducible,
    ← Associates.mk_pow,Associates.mk_le_mk_iff_dvd,
    (finite_m v.asIdeal hj).pow_dvd_iff_le_multiplicity]

local notation "δ" => differentIdeal ℤ (𝓞 E)

omit [IsGalois ℚ E] in
theorem norm_different : Total (fun v : FinPlace E => -log (v.radius δ)) (logRootDiscriminant E) := by
  have hn : (δ : FracIdeal E) ≠ 0 := coeIdeal_ne_zero.2 differentIdeal_ne_bot
  constructor
  · apply Filter.eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius hn] with v hv
    simp [hv]
  · have hd := FinPlace.log_absNorm hn
    rw [coeIdeal_absNorm,absNorm_differentIdeal E,Rat.cast_natCast,Nat.cast_natAbs,Int.cast_abs] at hd
    rw [wsum,logRootDiscriminant,hd,div_eq_mul_inv,finsum_mul]
    refine finsum_congr fun v => ?_
    change ((v.deg:ℝ) / Module.finrank ℚ E) * _ = _
    ring

include hm hg hu in
theorem deltaAt_radius (v : FinitePlace E) :
    deltaAt hζ v = -log ((place v).radius δ) := by
  let _ := finite_at v
  let _ : NeZero (prime v) := ⟨(prime_prime v).ne_zero⟩
  let _ := lies_above (prime_prime v) (prime_above v)
  have hw : depth (place v).asIdeal (localParam hζ v) = 1 := by
    have hv := localParam_spec hζ hm hg hu v
    have hz : localParam hζ v ≠ 0 := fun h => by rw [h,map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
    rw [(place v).intValuation_eq_exp_neg_multiplicity hz,WithZero.exp_inj] at hv
    unfold depth
    omega
  have h := hilbert (place v).asIdeal (place v).ne_bot hw
  have hn : (δ : FracIdeal E) ≠ 0 := coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hp : (0:ℝ) < (place v).resPrime.val := by exact_mod_cast (prime_prime v).pos
  rw [(place v).radius_eq hn,frac_count _ (J:=δ) differentIdeal_ne_bot,h,
    Real.log_zpow,FinPlace.step,Real.log_rpow hp]
  simp only [deltaAt,inertiaFee,← sum_div,← sum_mul,← Nat.cast_sum,depth,
    inertia_card (prime_prime v) (place v).asIdeal,Int.cast_neg,Int.cast_natCast]
  unfold FinPlace.e prime
  ring

include hm hg hu in
theorem delta_total : Total (fun v : FinPlace E => deltaAt hζ v.mathlib) (logRootDiscriminant E) := by
  apply (norm_different (E:=E)).congr
  intro v
  rw [deltaAt_radius hζ hm hg hu]
  simp [Relative.place,FinPlace.mathlib]

theorem delta_zero (v : FinitePlace E) (hv : v ∉ ramSet E M) : deltaAt hζ v = 0 := by
  have hp := prime_prime v
  let _ : NeZero (prime v) := ⟨hp.ne_zero⟩
  have ht : (discr E).natAbs < prime v := by
    by_contra! h
    exact hv (mem_union_right _ (mem_biUnion.mpr ⟨prime v,mem_range.mpr (by omega),prime_above v⟩))
  let _ := lies_above hp (prime_above v)
  have hc := (inertia_card hp (place v).asIdeal).trans
    (Up.good_large E hp ht _ inferInstance inferInstance)
  rw [Nat.card_eq_fintype_card] at hc
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hs : ∀ σ : inertia (place v).asIdeal, σ.val = 1 :=
    fun σ => congrArg Subtype.val (Subsingleton.elim σ 1)
  have h0 := depth_zero (place v).asIdeal
  unfold depth at h0
  simp only [deltaAt,inertiaFee,hs,one_smul,sub_self,h0,Nat.cast_zero,zero_mul,zero_div,sum_const_zero]

def ramFin (E : Type) [Field E] [NumberField E] (M : ℕ) := (ramSet E M).image Relative.place

include hm hg hu in
theorem different_total : differentSum hζ = logRootDiscriminant E := by
  have he : ∀ v : FinPlace E, v ∉ ramFin E M → deltaAt hζ v.mathlib = 0 := by
    intro v hv
    apply delta_zero
    exact fun h => hv (mem_image.mpr ⟨_,h,FinitePlace.equivHeightOneSpectrum.apply_symm_apply v⟩)
  rw [(delta_total hζ hm hg hu).eq_sum _ he,ramFin,sum_image
    ((show Function.Injective (Relative.place (E:=E)) from FinitePlace.equivHeightOneSpectrum.injective).injOn)]
  exact sum_congr rfl fun v _ => by rw [place_mathlib]; rfl

include hm hg hu in
theorem packet_energy (a X : ℝ) (S : Actual E) :
    (packet hζ a X S).energy (Fintype.card Gal(E/ℚ)) (logRootDiscriminant E) =
      actual hζ a X S S / 2 := by
  rw [← different_total hζ hm hg hu,packet_split]

end
end Erdos137.Price
#print axioms Erdos137.Price.packet_energy
#print axioms Erdos137.Price.different_total
