import ScalarFrameCarryRoot
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Root
open _root_.Polynomial
variable [IsDomain R] (s : Uniform R F) {n : ℕ}

theorem outside : s.T ∉ (RingHom.ker s.reduce)^2 := by
  have hker : RingHom.ker s.reduce = Ideal.span {s.T} := by
    ext x
    exact (s.zero x).trans Ideal.mem_span_singleton.symm
  rw [hker,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  rintro ⟨y,hy⟩
  have hh : 1 = s.T*y := by
    apply mul_left_cancel₀ s.ne
    rw [mul_one,← mul_assoc,← pow_two]
    exact hy
  have he := congrArg s.reduce hh
  rw [map_one,map_mul,(s.zero s.T).mpr (dvd_refl _),zero_mul] at he
  exact one_ne_zero he

theorem irreducible (hn : 0 < n) : Irreducible (poly s n) := by
  let P := RingHom.ker s.reduce
  have hm : (poly s n).Monic := monic_X_pow_sub_C _ hn.ne'
  refine irreducible_of_eisenstein_criterion (P:=P) (RingHom.ker_isPrime s.reduce) ?_ ?_ (positive s hn) ?_
    hm.isPrimitive
  · rw [hm.leadingCoeff]
    simp [P]
  · intro k hk
    rw [poly,degree_X_pow_sub_C hn] at hk
    have hk' : k < n := by exact_mod_cast hk
    have hT := (s.zero s.T).mpr (dvd_refl _)
    simp [poly,coeff_sub,coeff_C,coeff_X_pow,hk'.ne,P]
    split <;> simp [hT]
  · simpa [poly,coeff_sub,coeff_C,coeff_X_pow,hn.ne',hn.ne,P] using outside s

theorem domain [UniqueFactorizationMonoid R] (hn : 0 < n) : IsDomain (Ext s n) :=
  AdjoinRoot.isDomain_of_prime (irreducible s hn).prime

variable {K : Type} [Field K] (r : 𝓞 K →+* R) (δ : 𝓞 K)

def model (hn : 0 < n) (hr : Function.Surjective (s.reduce.comp r))
    (hδ : r δ = s.T) : Model K n δ (Ext s n) F where
  s := uniform s hn
  r := (embed s n).comp r
  pow := by
    rw [RingHom.comp_apply,hδ]
    exact pow s n
  onto := by
    intro y
    obtain ⟨x,rfl⟩ := hr y
    exact ⟨x,red_embed s hn _⟩

end Root

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
