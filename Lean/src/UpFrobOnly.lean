import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Beal.Frobenius
namespace Erdos137.PrimeSplit
open NumberField Filter Finset Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

def Acts (v : FinPlace E) (σ : Gal(E/ℚ)) :=
  ∀ x : 𝓞 E, v.abv (σ x - (x:E)^v.resPrime.val) < 1

theorem separate (σ τ : Gal(E/ℚ)) :
    ∀ᶠ v : FinPlace E in cofinite, Acts v σ → Acts v τ → σ = τ := by
  by_cases he : σ = τ
  · exact Eventually.of_forall fun _ _ _ => he
  obtain ⟨x,hx⟩ : ∃ x : 𝓞 E, σ (x:E) ≠ τ (x:E) := by
    by_contra! hh
    apply he
    ext y
    obtain ⟨a,b,_,ha⟩ := IsFractionRing.div_surjective (𝓞 E) y
    rw [← ha,map_div₀,map_div₀]
    exact congrArg₂ (· / ·) (hh a) (hh b)
  have hv : ∀ᶠ v : FinPlace E in cofinite, v.abv (σ (x:E) - τ (x:E)) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr hx))
  filter_upwards [hv] with v h
  intro hs ht
  have hb : v.abv (σ (x:E) - τ (x:E)) < 1 := by
    rw [show σ (x:E) - τ (x:E) =
      (σ (x:E) - (x:E)^v.resPrime.val) + - (τ (x:E) - (x:E)^v.resPrime.val) by ring]
    exact (v.isNonarchimedean _ _).trans_lt (max_lt (hs x) (by rw [map_neg_eq_map]; exact ht x))
  exact ((ne_of_lt hb) h).elim

theorem over_cofinite {P : FinPlace E → Prop}
    (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : FinPlace E, v.resPrime = p → P v := by
  have hh : {v | ¬P v}.Finite := h
  filter_upwards [(hh.image FinPlace.resPrime).eventually_cofinite_notMem] with p hp
  exact fun v hv => Classical.byContradiction fun hn => hp ⟨v,hn,hv⟩

theorem only_frob :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : FinPlace E, v.resPrime = p →
      ∀ σ : Gal(E/ℚ), Acts v σ → frob v = σ := by
  apply over_cofinite
  have ht : ∀ᶠ v : FinPlace E in cofinite, ∀ σ τ : Gal(E/ℚ),
      Acts v σ → Acts v τ → σ = τ :=
    eventually_all.mpr fun σ => eventually_all.mpr fun τ => separate σ τ
  exact ht.mono fun v hv σ h => hv _ _ (frob_spec v) h

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.only_frob
