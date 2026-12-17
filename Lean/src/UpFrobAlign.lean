import UpPlaceAverage
import UpFrobOnly
namespace Erdos137.PrimeSplit
open NumberField Filter Finset Module OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
attribute [local instance] primes_fact
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (p : Nat.Primes)
    (ι : E →+* PadicAlgCl p.val) (g : Gal(E/ℚ))

def geometric := ∀ x : 𝓞 E, ‖ι (g x)^p.val - ι x‖ < 1

omit [IsGalois ℚ E] in
theorem turns (h : geometric p ι g) (σ : Gal(E/ℚ)) :
    Acts (atHom p ι σ) (σ⁻¹ * g⁻¹ * σ) := by
  intro x
  let y := RingOfIntegers.mapRingHom (σ.trans g.symm).toRingEquiv.toRingHom x
  have hy : (y:E) = g.symm (σ x) := rfl
  have ht := h y
  rw [hy, AlgEquiv.apply_symm_apply, norm_sub_rev] at ht
  rw [below_hom]
  change (PPlace.ofHom p.val (orbit p ι σ)).val.abv _ < _
  rw [PPlace.abv_ofHom,map_sub,map_pow]
  change ‖ι (σ (σ.symm (g.symm (σ x)))) - ι (σ x)^p.val‖ < 1
  rw [AlgEquiv.apply_symm_apply]
  exact ht

def share (a : Gal(E/ℚ)) (p : Nat.Primes) :=
  ∑ v ∈ pPlaces E p.val, v.place.weight * (if frob v = a then (1:ℝ) else 0)

def twists (a : Gal(E/ℚ)) :=
  (univ.filter (fun σ : Gal(E/ℚ) => σ⁻¹ * g * σ = a)).card

theorem frob_share :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : E →+* PadicAlgCl p.val) (g : Gal(E/ℚ)),
      geometric p ι g → ∀ a : Gal(E/ℚ),
      share a p = (twists g a⁻¹:ℝ) / Fintype.card Gal(E/ℚ) := by
  filter_upwards [only_frob (E:=E)] with p hp
  intro ι g h a
  unfold share
  rw [← average_hom p ι (fun v => if frob v = a then (1:ℝ) else 0)]
  congr 1
  rw [twists,← sum_boole]
  refine sum_congr rfl fun σ _ => ?_
  rw [hp _ (below_hom p ι σ) _ (turns p ι g h σ)]
  have he : σ⁻¹ * g⁻¹ * σ = a ↔ σ⁻¹ * g * σ = a⁻¹ := by
    rw [← inv_inj (a:=σ⁻¹ * g⁻¹ * σ)]
    simp [mul_assoc]
  simp only [he]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.turns
#print axioms Erdos137.PrimeSplit.frob_share
