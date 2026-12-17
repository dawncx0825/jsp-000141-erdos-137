import ScalarFrameCarryTranslate
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
variable {p : ℕ}
theorem unit (hp : p.Prime) {x : 𝓞 K} (hx : x ≠ 0)
    (hsmall : (Algebra.norm ℤ x).natAbs < p) : IsUnit (modO p x) := by
  let a := (Algebra.norm ℤ x).natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  have hpa := hp.coprime_iff_not_dvd.mpr fun h => not_le_of_gt hsmall (Nat.le_of_dvd ha h)
  have hd : x ∣ (a:𝓞 K) := by
    rw [← Ideal.mem_span_singleton]
    simpa only [Ideal.absNorm_span_singleton] using
      Ideal.absNorm_mem (Ideal.span ({x} : Set (𝓞 K)))
  have hc : IsCoprime (p : 𝓞 K) (a:𝓞 K) := hpa.cast
  have hz : modO p (p : 𝓞 K) = 0 := modO_eq_zero.mpr (dvd_refl _)
  have hu := hc.map (modO p)
  rw [hz,isCoprime_zero_left] at hu
  exact isUnit_of_dvd_unit (map_dvd (modO p) hd) hu

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
