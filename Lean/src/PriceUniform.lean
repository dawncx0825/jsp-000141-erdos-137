import PriceRestrict

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M:ℤ)})]
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)

include hm hg hu in
theorem uniformizer : multiplicity P (Ideal.span {hζ.toInteger - 1}) = 1 := by
  let _ : Fact M.Prime := ⟨hm⟩
  let p := Ideal.span {(M:ℤ)}
  have h0 : p.map (algebraMap ℤ (𝓞 E)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (by simpa [p] using hm.ne_zero)
  have he : multiplicity P (Ideal.span {hζ.toInteger - 1} ^ (M-1)) = M-1 := by
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime M hζ),
      ← inertia_card_M hζ hm P hg hu,inertia_card hm P,
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P h0]
    unfold p
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  have hq : Prime P := (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot
    (show p ≠ ⊥ by simpa [p] using hm.ne_zero) P)).mpr inferInstance
  have hn := Nat.sub_pos_of_lt hm.one_lt
  have hf : FiniteMultiplicity P (Ideal.span {hζ.toInteger - 1} ^ (M-1)) := by
    by_contra hf
    rw [multiplicity_eq_zero_of_not_finiteMultiplicity hf] at he
    exact hn.ne he
  have hf' : FiniteMultiplicity P (Ideal.span {hζ.toInteger - 1}) := by
    obtain ⟨x,hx⟩ := dvd_pow_self (Ideal.span {hζ.toInteger - 1}) hn.ne'
    rw [hx] at hf
    exact hf.mul_left
  rw [FiniteMultiplicity.multiplicity_pow hq hf'] at he
  exact Nat.eq_of_mul_eq_mul_left hn (he.trans (Nat.mul_one _).symm)

include hm hg hu in
theorem inertia_diff (σ : inertia P) (hs : σ ≠ 1) :
    multiplicity P (Ideal.span {σ.val • (hζ.toInteger - 1) - (hζ.toInteger - 1)}) = 1 := by
  have ht : 1 < expo hζ σ.val := by
    have hb := (bounds hζ hm.one_lt σ.val).1
    by_contra! hh
    apply hs
    apply inertia_injective hζ hm P hg hu
    apply Subtype.ext
    exact (le_antisymm hh hb).trans (expo_one hζ hm).symm
  have hd : (expo hζ σ.val - 1).Coprime M := by
    have hb := (bounds hζ hm.one_lt σ.val).2
    exact (hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have ha := hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime hd
  have he : σ.val • (hζ.toInteger - 1) - (hζ.toInteger - 1) =
      (hζ.toInteger ^ (expo hζ σ.val-1) - 1)*hζ.toInteger := by
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel ht.le]
    apply RingOfIntegers.ext
    change σ.val (ζ - 1) - (ζ - 1) = ζ ^ expo hζ σ.val - ζ
    rw [map_sub,map_one,show ζ ^ expo hζ σ.val = _ from hζ.autToPow_spec ℚ _]
    ring
  rw [he,← Ideal.span_singleton_eq_span_singleton.mpr (ha.trans
    (associated_mul_unit_right _ _ (hζ.toInteger_isPrimitiveRoot.isUnit hm.ne_zero)))]
  exact uniformizer hζ hm P hg hu

end
end Erdos137.Price
#print axioms Erdos137.Price.inertia_diff
