import UpPrime
import PriceInertia
import ScalarFiberSize

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section

variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(M:ℤ)})]

omit [IsGalois ℚ E] [P.IsPrime] in
theorem restricted_inertia (K : Type) [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
    (σ : inertia P) : σ.val.restrictNormal K ∈ inertia (P.under (𝓞 K)) := by
  intro x
  rw [Submodule.mem_toAddSubgroup,Ideal.mem_under,map_sub]
  have he : algebraMap (𝓞 K) (𝓞 E) (σ.val.restrictNormal K • x) =
      σ.val • algebraMap (𝓞 K) (𝓞 E) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ.val K (x:K))
  rw [he]
  exact σ.property _

omit [IsGalois ℚ E] in
include hm in
theorem inertia_fixed (hu : Up.good K M) (σ : inertia P) (x : K) :
    σ.val (algebraMap K E x) = algebraMap K E x := by
  let Q := P.under (𝓞 K)
  have hc : Nat.card (inertia Q) = 1 := (inertia_card hm Q).trans (hu Q inferInstance inferInstance)
  rw [Nat.card_eq_fintype_card] at hc
  have hsub : Subsingleton (inertia Q) := (Fintype.card_le_one_iff_subsingleton).mp hc.le
  have he : σ.val.restrictNormal K = 1 := congrArg Subtype.val
    (Subsingleton.elim (⟨σ.val.restrictNormal K,restricted_inertia P K σ⟩ : inertia Q) 1)
  rw [← AlgEquiv.restrictNormal_commutes,he]
  rfl

include hm in
theorem inertia_injective (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Up.good K M) : Function.Injective (fun σ : inertia P => tag hζ hm σ.val) := by
  intro σ τ he
  apply Subtype.ext
  refine determined K hg σ.val τ.val ?_ (fun x => ?_)
  · have hh : expo hζ σ.val = expo hζ τ.val := congrArg Subtype.val he
    exact (hζ.autToPow_spec ℚ σ.val).symm.trans
      ((congrArg (fun n : ℕ => ζ^n) hh).trans (hζ.autToPow_spec ℚ τ.val))
  · rw [inertia_fixed hm P hu σ,inertia_fixed hm P hu τ]

include hm in
def inertiaEquiv (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Up.good K M) : inertia P ≃ ↥(tags M) := by
  have hh : Fintype.card ↥(tags M) ≤ Fintype.card (inertia P) := by
    rw [Fintype.card_coe,tags_prime hm,Nat.card_Ico,← Nat.card_eq_fintype_card]
    exact inertia_lower hζ hm P
  have hi := inertia_injective hζ hm P hg hu
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) hh⟩)

include hζ hm in
theorem inertia_card_M (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Up.good K M) : Nat.card (inertia P) = M-1 := by
  rw [Nat.card_congr (inertiaEquiv hζ hm P hg hu),Nat.card_eq_fintype_card,
    Fintype.card_coe,tags_prime hm,Nat.card_Ico]

include hm in
theorem inertia_sum (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Up.good K M) (b g : Gal(E/ℚ)) (f : ℕ → ℝ) :
    (∑ σ : inertia P, f (expo hζ (b * σ.val * g))) = ∑ j ∈ tags M, f j := by
  let e := (inertiaEquiv hζ hm P hg hu).trans (relabel hm (hζ.autToPow ℚ (b*g)))
  have he : ∀ σ : inertia P, tag hζ hm (b*σ.val*g) = e σ := by
    intro σ
    apply tag_ext hm
    unfold e
    rw [Equiv.trans_apply,relabel_cast]
    change (expo hζ (b*σ.val*g):ZMod M) = _ * (expo hζ σ.val:ZMod M)
    simp only [expo,ZMod.natCast_zmod_val,map_mul,Units.val_mul]
    ring
  calc
    _ = ∑ σ : inertia P, f (e σ).val :=
      sum_congr rfl fun σ _ => congrArg f (congrArg Subtype.val (he σ))
    _ = ∑ j : ↥(tags M), f j.val := e.sum_comp (fun j => f j.val)
    _ = _ := sum_attach _ _

end
end Erdos137.Price
#print axioms Erdos137.Price.inertia_injective
#print axioms Erdos137.Price.inertiaEquiv

#print axioms Erdos137.Price.inertia_sum
