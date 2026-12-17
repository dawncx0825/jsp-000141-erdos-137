import PriceFrob

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M:ℤ)})]

include hm in
theorem inertia_card : Nat.card (inertia P) = P.ramificationIdx ℤ := by
  let _ : Fact M.Prime := ⟨hm⟩
  let _ : (Ideal.span {(M:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hm.ne_zero : (M:ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp hm)
  rw [inertia,Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(M:ℤ)}),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(E/ℚ)]

include hζ hm in
theorem inertia_lower : M-1 ≤ Nat.card (inertia P) := by
  let _ : Fact M.Prime := ⟨hm⟩
  let p := Ideal.span {(M:ℤ)}
  have h0 : p.map (algebraMap ℤ (𝓞 E)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (by simpa [p] using hm.ne_zero)
  have he : Nat.card (inertia P) = multiplicity P (p.map (algebraMap ℤ (𝓞 E))) := by
    rw [inertia_card hm P,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P h0]
  have hf : FiniteMultiplicity P (p.map (algebraMap ℤ (𝓞 E))) := by
    by_contra hf
    rw [multiplicity_eq_zero_of_not_finiteMultiplicity hf] at he
    exact Nat.card_pos.ne' he
  rw [he]
  apply hf.le_multiplicity_of_pow_dvd
  have hm' : (M : 𝓞 E) ∈ P := by
    have h : (M:ℤ) ∈ P.under ℤ := by rw [← Ideal.over_def P p]; exact Ideal.subset_span (by simp)
    simpa using (Ideal.mem_under ℤ P).mp h
  have hw := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime M hζ
  have hh : hζ.toInteger - 1 ∈ P := by
    have hy : (hζ.toInteger - 1)^(M-1) ∈ P := P.mem_of_dvd hw.symm.dvd hm'
    exact Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) _ hy
  rw [Ideal.dvd_iff_le]
  unfold p
  rw [Ideal.map_span,Set.image_singleton,map_natCast,
    Ideal.span_singleton_eq_span_singleton.mpr hw.symm,← Ideal.span_singleton_pow]
  exact Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh)) _

end
end Erdos137.Price
#print axioms Erdos137.Price.inertia_lower
