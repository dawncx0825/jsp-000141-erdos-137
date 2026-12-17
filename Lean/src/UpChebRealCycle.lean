import UpChebRealOrbit
import UpChebRealMass

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Real
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinPlace K} {a : 𝓞 K}

theorem norm_product (a : 𝓞 K) :
    (∏ d : Gal(K/ℚ), d • a) = (Algebra.norm ℤ a : 𝓞 K) := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K (∏ d : Gal(K/ℚ), d • a) = algebraMap (𝓞 K) K (Algebra.norm ℤ a : 𝓞 K)
  rw [map_prod,map_intCast]
  have he := Algebra.norm_eq_prod_automorphisms ℚ (a:K)
  rw [← Algebra.coe_norm_int,map_intCast] at he
  exact he.symm

omit [IsGalois ℚ K] in
theorem generator_norm (ha : Ideal.span {a} = v.asIdeal) (hf : v.f = 1) :
    (Algebra.norm ℤ a).natAbs = v.resPrime.val := by
  rw [← Ideal.absNorm_span_singleton,ha,v.absNorm_eq,hf,pow_one]

def cycleStep (he : v.e = 1) (hf : v.f = 1) (ha : Ideal.span {a} = v.asIdeal)
    (g d : Gal(K/ℚ)) : Step ((g*d) • v) Unit :=
  selectedStep (by simpa using he) (by simpa using hf) (fun _ => g) (fun _ _ _ => rfl)
    (d • a) (by rw [conjugate_span ha]; simp [mul_smul])

theorem cycle_product (he : v.e = 1) (hf : v.f = 1) (ha : Ideal.span {a} = v.asIdeal)
    (g : Gal(K/ℚ)) :
    ∃ z : ℤ, z.natAbs = v.resPrime.val ∧
      (∏ d : Gal(K/ℚ), (cycleStep he hf ha g d).factor) = (z : 𝓞 K) :=
  ⟨Algebra.norm ℤ a,generator_norm ha hf,norm_product a⟩

theorem cycles {p : Nat.Primes} {C : ℝ} (hp : PrimeSplit.Eligible K C p)
    (g : Gal(K/ℚ)) :
    ∃ (v : Gal(K/ℚ) → FinPlace K) (s : ∀ d, Step (v d) Unit) (z : ℤ),
      z.natAbs = p.val ∧ (∏ d, (s d).factor) = (z : 𝓞 K) ∧
      (∀ d, (v d).resPrime = p ∧ (v d).abv (discr K) = 1 ∧ (v d).e = 1 ∧
        (v d).f = 1 ∧ (s d).g () = g ∧
        ∀ σ : K →+* ℂ, ‖σ (s d).factor‖ ≤ exp (log p.val / Module.finrank ℚ K + C)) := by
  obtain ⟨v,a,rfl,hu,he,hf,ha,hb⟩ := hp
  obtain ⟨z,hz,hprod⟩ := cycle_product he hf ha g
  refine ⟨fun d => (g*d) • v,cycleStep he hf ha g,z,hz,hprod,?_⟩
  intro d
  refine ⟨by simp,by simp [FinPlace.abv_smul,hu],by simpa using he,by simpa using hf,rfl,?_⟩
  intro σ
  exact hb (σ.comp (d : K →+* K))

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.cycles
