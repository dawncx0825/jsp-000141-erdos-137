import PriceDual
import PricePeel

namespace Erdos137.Price
open NumberField Finset Polynomial
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  (P : Ideal (𝓞 E)) [hP : P.IsMaximal] (hp : P ≠ ⊥)

omit [NumberField E] hP in
theorem depth_sub (x y : 𝓞 E) : depth P (x-y) = depth P (y-x) := by
  unfold depth
  rw [← neg_sub,Ideal.span_singleton_neg]

omit [NumberField E] hP in
theorem depth_zero : depth P 0 = 0 := by
  rw [depth,Ideal.span_singleton_eq_bot.mpr rfl]
  exact multiplicity_zero_right _

include hp in
theorem depth_prod {ι : Type} (s : Finset ι) (a : ι → 𝓞 E) (h : ∀ i ∈ s, a i ≠ 0) :
    depth P (∏ i ∈ s, a i) = ∑ i ∈ s, depth P (a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,depth,multiplicity_eq_zero_of_not_dvd]
    rw [Ideal.dvd_span_singleton]
    exact Ideal.one_notMem P
  | @insert i s hi ih =>
    have ht := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,depth_mul P hp (h i (mem_insert_self ..))
      (prod_ne_zero_iff.mpr ht),ih ht]

variable [IsGalois ℚ E] [Finite (𝓞 E ⧸ P)] {w : 𝓞 E} (hw : depth P w = 1)

include hp hw in
theorem hilbert_lower :
    (∑ σ ∈ univ.erase (1 : inertia P), depth P (w - σ.val • w)) ≤
      multiplicity P (differentIdeal ℤ (𝓞 E)) := by
  apply (finite_m P differentIdeal_ne_bot).le_multiplicity_of_pow_dvd
  rw [Ideal.dvd_iff_le]
  intro x hx
  obtain ⟨c,hc⟩ := delta_integral hx
  have h := peel P hp (univ.erase (1 : inertia P)) _ (uniform_injective P hw)
    w x 1 0 (by simp)
  rw [zero_add] at h
  apply h
  intro n
  choose F hF using fun i => approx_param P hw (RingOfIntegers.basis E i) n
  let f := ∑ i, C (c i) * F i
  have ht (σ : inertia P) :
      (if σ.val = 1 then x else 0) - f.eval (σ.val • w) ∈ P^n := by
    rw [← hc]
    simp only [f,eval_finsetSum,eval_mul,eval_C,← sum_sub_distrib,← mul_sub]
    exact Ideal.sum_mem _ fun i _ => (P^n).mul_mem_left (c i) (hF i σ)
  refine ⟨f,by simpa using ht 1,fun σ hs => ?_⟩
  have he : σ.val ≠ 1 := fun he => (mem_erase.mp hs).1 (Subtype.ext he)
  simpa [he] using ht σ

include hp hw in
theorem hilbert_upper :
    multiplicity P (differentIdeal ℤ (𝓞 E)) ≤
      ∑ σ ∈ univ.erase (1 : inertia P), depth P (w - σ.val • w) := by
  have hn (g : Gal(E/ℚ)) : ∃ x : 𝓞 E, (g ∈ inertia P → x = w) ∧ (g ∉ inertia P → g • x - x ∉ P) := by
    by_cases h : g ∈ inertia P
    · exact ⟨w,fun _ => rfl,fun h' => False.elim (h' h)⟩
    · rw [inertia,Ideal.mem_inertia] at h
      obtain ⟨x,hx⟩ := not_forall.mp h
      exact ⟨x,fun hg => False.elim (hx (Ideal.mem_inertia.mp hg x)),fun _ => hx⟩
  choose a ha using hn
  let d := fun g : Gal(E/ℚ) => a g - g • a g
  let s := univ.erase (1 : Gal(E/ℚ))
  have hd (g : Gal(E/ℚ)) (hg : g ∈ s) : d g ≠ 0 := by
    by_cases h : g ∈ inertia P
    · unfold d
      rw [(ha g).1 h]
      exact sub_ne_zero.mpr fun e => (mem_erase.mp hg).1 (congrArg Subtype.val
        (uniform_injective P hw (a₁:=⟨g,h⟩) (a₂:=1) (by simpa using e.symm)))
    · exact sub_ne_zero.mpr fun e => (ha g).2 h (by rw [← e,sub_self]; simp)
  have hx : (∏ g ∈ s, d g) ∈ P^(multiplicity P (differentIdeal ℤ (𝓞 E))) :=
    (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd ..)) (product_different a)
  rw [depth_mem P (prod_ne_zero_iff.mpr hd),depth_prod P hp s d hd] at hx
  refine hx.trans_eq ?_
  have he : ∑ g ∈ s, depth P (d g) = ∑ g ∈ s with g ∈ inertia P, depth P (d g) := by
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ inertia P
    · simp [hg]
    · rw [ite_eq_right hg]
      unfold d
      rw [depth_sub,depth,multiplicity_eq_zero_of_not_dvd]
      rw [Ideal.dvd_span_singleton]
      exact (ha g).2 hg
  rw [he]
  symm
  apply sum_bij (fun σ _ => σ.val)
  · intro σ hs
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_erase.mp hs).1 (Subtype.ext h),mem_univ _⟩,
      σ.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro g hg
    obtain ⟨hs,hg⟩ := mem_filter.mp hg
    exact ⟨⟨g,hg⟩,mem_erase.mpr ⟨fun h => (mem_erase.mp hs).1 (congrArg Subtype.val h),mem_univ _⟩,rfl⟩
  · intro σ _
    unfold d
    rw [(ha _).1 σ.property]

include hp hw in
theorem hilbert :
    multiplicity P (differentIdeal ℤ (𝓞 E)) = ∑ σ : inertia P, depth P (σ.val • w - w) := by
  rw [le_antisymm (hilbert_upper P hp hw) (hilbert_lower P hp hw)]
  rw [← add_sum_erase univ (fun σ : inertia P => depth P (σ.val • w - w)) (mem_univ 1)]
  simp only [Subgroup.coe_one,one_smul,sub_self,depth_zero,zero_add]
  exact sum_congr rfl fun _ _ => depth_sub P _ _

end
end Erdos137.Price
#print axioms Erdos137.Price.hilbert
