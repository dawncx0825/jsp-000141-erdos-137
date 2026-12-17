import UpChebPolarPlaces
import UpPolarCRT
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Function
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {n M : ℕ}
  (v : I → FinPlace K)
open Erdos137.Scalar.Frame.Cold.Prior
open Real Module

abbrev orbitIdeal (j : I × Gal(K/ℚ)) := (j.2 • v j.1).asIdeal

abbrev orbitField (j : I × Gal(K/ℚ)) := 𝓞 K ⧸ orbitIdeal v j

theorem orbit_distinct (h : Injective (fun i => (v i).resPrime.val))
    (he : ∀ i, (v i).e = 1) (hf : ∀ i, (v i).f = 1) : Injective (orbitIdeal v) := by
  rintro ⟨i,g⟩ ⟨j,l⟩ hi
  have hu : g • v i = l • v j := IsDedekindDomain.HeightOneSpectrum.ext hi
  have hij : i = j := h (by simpa using congrArg (fun u : FinPlace K => u.resPrime.val) hu)
  subst j
  exact congrArg (Prod.mk i) (split_orbit (he i) (hf i) (a₁:=g) (a₂:=l) hi)

theorem orbit_card (hf : ∀ i, (v i).f = 1) (j : I × Gal(K/ℚ)) :
    Nat.card (orbitField v j) = (v j.1).resPrime.val := by
  unfold orbitField orbitIdeal
  have hf' : (j.2 • v j.1).f = 1 := by simp [hf]
  have hc : Nat.card (𝓞 K ⧸ (j.2 • v j.1).asIdeal) = (j.2 • v j.1).resPrime.val := by
    rw [← pow_one (j.2 • v j.1).resPrime.val,← hf',← FinPlace.absNorm_eq,Ideal.absNorm_apply]
    rfl
  simpa using hc

theorem orbit_coprime (h : Injective (fun i => (v i).resPrime.val))
    (he : ∀ i, (v i).e = 1) (hf : ∀ i, (v i).f = 1) :
    Pairwise (fun i j => IsCoprime (orbitIdeal v i) (orbitIdeal v j)) := by
  intro i j hij
  exact Ideal.isCoprime_of_isMaximal (fun e => hij (orbit_distinct v h he hf e))

def orbitMod := ∏ i, (v i).resPrime.val

theorem orbit_lift (h : Injective (fun i => (v i).resPrime.val))
    (he : ∀ i, (v i).e = 1) (hf : ∀ i, (v i).f = 1)
    (hn : 0 < n) (hp : ∀ i, n.Coprime (v i).resPrime.val) :
    ∃ y : (ModO K n × (∀ j, orbitField v j)) → 𝓞 K,
      (∀ x, modO n (y x) = x.1) ∧
      (∀ x j, Ideal.Quotient.mk (orbitIdeal v j) (y x) = x.2 j) ∧
      ∀ (σ : K →+* ℂ) x, ‖σ (y x:K)‖ ≤
        ModO.repConstant (RingOfIntegers.basis K) * (n*orbitMod v:ℕ) := by
  refine bounded_lift _ (orbit_coprime v h he hf) ?_ ?_ ?_
  · intro j
    unfold orbitIdeal
    rw [FinPlace.natCast_mem]
    simp only [FinPlace.resPrime_smul]
    exact (dvd_prod_of_mem (f:=fun i => (v i).resPrime.val) (mem_univ j.1))
  · exact Nat.Coprime.prod_right fun i _ => hp i
  exact Nat.mul_pos hn (prod_pos fun i _ => (v i).resPrime.property.pos)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.orbit_lift
#print axioms Erdos137.Calibration.orbit_card

