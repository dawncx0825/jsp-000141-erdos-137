import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Beal.Frobenius
namespace Erdos137.PrimeSplit
open NumberField Filter Finset Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open scoped Classical
noncomputable section

attribute [local instance] primes_fact
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (p : Nat.Primes)
  (ι : E →+* PadicAlgCl p.val)

def orbit (σ : Gal(E/ℚ)) : E →+* PadicAlgCl p.val :=
  ι.comp σ.toRingEquiv.toRingHom

theorem orbit_bij : Function.Bijective (orbit p ι) := by
  have h : Function.Injective (orbit p ι) := by
    intro σ τ he
    ext x
    exact ι.injective (DFunLike.congr_fun he x)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨h,?_⟩
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,NumberField.Embeddings.card]

def atHom (σ : Gal(E/ℚ)) : FinPlace E := (PPlace.ofEmb (orbit p ι σ)).val

omit [IsGalois ℚ E] in
theorem below_hom (σ : Gal(E/ℚ)) : (atHom p ι σ).resPrime = p :=
  Subtype.ext (PPlace.ofEmb (orbit p ι σ)).property

theorem average_hom (f : FinPlace E → ℝ) :
    (∑ σ, f (atHom p ι σ)) / (Fintype.card Gal(E/ℚ):ℝ) =
      ∑ v ∈ pPlaces E p.val, v.place.weight * f v := by
  let F : Place E → ℝ := fun w => match w with
    | .inf _ => 0
    | .fin v => f v
  have h := Emb.expect_place (some p) F
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card] at h
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    exact Fintype.sum_equiv (Equiv.ofBijective (orbit p ι) (orbit_bij p ι)) _ _ (fun _ => rfl)
  rw [finsum_eq_sum_of_support_subset _ (s := (pPlaces E p.val).image Place.fin),
    sum_image Place.fin_injective.injOn]
  · refine sum_congr rfl fun v hv => ?_
    have he : (Place.fin v).base = some p := congrArg some (Subtype.ext (mem_pPlaces.mp hv))
    rw [ite_eq_left he]
  · intro w hw
    by_cases he : w.base = some p
    · cases w with
      | inf u => cases he
      | fin v => exact mem_image.mpr ⟨v,mem_pPlaces.mpr
          (congrArg Subtype.val (Option.some.inj he)),rfl⟩
    · exact False.elim (hw (ite_eq_right he))

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.average_hom
