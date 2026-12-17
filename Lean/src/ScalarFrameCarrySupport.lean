import ScalarFrameCarryBox
import UpChebRealOrbit
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

variable (T : Finset (FinPlace K))

def support := ∏ p ∈ T.image (fun v => v.resPrime.val), p
def Closed := ∀ v ∈ T, ∀ w : FinPlace K, v.resPrime.val = w.resPrime.val → w ∈ T

theorem support_pos : 0 < support T := by
  refine prod_pos fun p hp => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact v.resPrime.property.pos

variable {T}
theorem support_dvd (v : FinPlace K) (hv : v ∈ T) : v.resPrime.val ∣ support T :=
  dvd_prod_of_mem (fun p => p) (mem_image.mpr ⟨v,hv,rfl⟩ :
    v.resPrime.val ∈ T.image (fun w => w.resPrime.val))

theorem Closed.dvd_iff (hT : Closed T) (v : FinPlace K) :
    v.resPrime.val ∣ support T ↔ v ∈ T := by
  refine ⟨fun h => ?_,support_dvd v⟩
  obtain ⟨p,hp,hm⟩ := (v.resPrime.property.prime.dvd_finsetProd_iff (fun p => p)).mp h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  exact hT w hw v ((Nat.prime_dvd_prime_iff_eq v.resPrime.property w.resPrime.property).mp hm).symm

theorem Closed.units (hT : Closed T) (v : FinPlace K) (hv : v ∉ T) :
    v.abv (support T) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 K) K),v.abv_eq_one_iff,v.natCast_mem,hT.dvd_iff]
  exact hv

theorem Closed.units_pow (hT : Closed T) (b : ℕ) (v : FinPlace K) (hv : v ∉ T) :
    v.abv (((support T)^b:ℕ):K) = 1 := by
  rw [Nat.cast_pow,map_pow,hT.units v hv,one_pow]

variable (T)
def multiplicity (v : FinPlace K) :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(support T:𝓞 K)})).factors

theorem nonzero : Ideal.span {(support T:𝓞 K)} ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (support_pos T).ne')

variable {T}

theorem Closed.present (hT : Closed T) (v : FinPlace K) : multiplicity T v ≠ 0 ↔ v ∈ T := by
  rw [multiplicity,Associates.count_ne_zero_iff_dvd (nonzero T) v.irreducible,
    Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,v.natCast_mem,hT.dvd_iff]

theorem Closed.product (hT : Closed T) :
    ∏ i : ↥T, i.val.asIdeal ^ multiplicity T i.val = Ideal.span {(support T : 𝓞 K)} := by
  let P := Ideal.span {(support T:𝓞 K)}
  have h : ∏ v ∈ T, v.maxPowDividing P = P := by
    refine Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_factorization (nonzero T))
    rw [finprod_def,dite_eq_left (Ideal.hasFiniteMulSupport (nonzero T))]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro v hv
      have hne : v.asIdeal ^ multiplicity T v ≠ 1 := (Set.Finite.mem_toFinset _).mp hv
      exact (hT.present v).mp fun he => hne (by rw [he,pow_zero])
    · intro v _ hv
      by_contra h
      apply hv
      exact (Set.Finite.mem_toFinset _).mpr h
  rw [← Finset.prod_attach] at h
  exact h

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
