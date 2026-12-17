import UpChebQuot
import UpFrobAlign
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.Arith.Place.QBot
namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical
noncomputable section
attribute [local instance] primes_fact
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (ι : E →ₐ[ℚ] qbar) (p : Nat.Primes) (e : qbar →+* Qpbar p.val)

theorem geo_project (σ : GK ground) (h : IsGeoFrobK ground e σ) :
    geometric p (e.comp ι.toRingHom) (quotient ι σ) := by
  obtain ⟨g,⟨_,hg⟩,he⟩ := h
  have hc : resCard ground e = p.val := by
    rw [resCard_eq_absNorm,FinPlace.absNorm_bot,resPrime_finPlace]
  rw [hc] at hg
  intro x
  have hx : ‖e (ι x)‖ ≤ 1 := by
    let t := e.comp ι.toRingHom
    change ‖t x‖ ≤ 1
    rw [← PPlace.abv_ofHom p.val]
    exact FinPlace.abv_le_one _ x
  change ‖e (ι (projection ι σ.val x))^p.val - e (ι x)‖ < 1
  rw [projection_eq,← he,resQ_apply]
  exact hg _ hx

theorem geo_twists (fr : FinPlace ground → GK ground)
    (hf : ∀ v, ∃ p : Nat.Primes, ∃ e : qbar →+* Qpbar p.val,
      finPlace ground e = v ∧ IsGeoFrobK ground e (fr v)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ a : Gal(E/ℚ),
      share a p = (twists (quotient ι (fr (FinPlace.botEquiv.symm p))) a⁻¹:ℝ) /
        Fintype.card Gal(E/ℚ) := by
  filter_upwards [frob_share (E:=E)] with p hp
  obtain ⟨r,e,he,hg⟩ := hf (FinPlace.botEquiv.symm p)
  have hr : r = p := by
    refine Eq.trans ?_ (FinPlace.botEquiv.apply_symm_apply p)
    rw [← he]
    exact Subtype.ext (resPrime_finPlace ground e).symm
  subst r
  exact hp _ _ (geo_project ι p e _ hg)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.geo_twists
