import UpPrime

namespace Erdos137.Price
open NumberField Finset IsLocalization Module Algebra
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

abbrev dualRing (E : Type) [Field E] [NumberField E] :=
  Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E)

omit [IsGalois ℚ E] in
theorem mem_different {x : 𝓞 E} :
    x ∈ differentIdeal ℤ (𝓞 E) ↔ ∀ z ∈ dualRing E, (x:E) * z ∈ (1 : Submodule (𝓞 E) E) := by
  have he : (x:E) ∈ coeSubmodule E (differentIdeal ℤ (𝓞 E)) ↔ x ∈ differentIdeal ℤ (𝓞 E) := by
    rw [mem_coeSubmodule]
    exact ⟨fun ⟨y,hy,h⟩ => (RingOfIntegers.ext h : y = x) ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  rw [← he,coeSubmodule_differentIdeal ℤ ℚ (𝓞 E),Submodule.mem_div_iff_forall_mul_mem]

abbrev IntegersIdx (E : Type) [Field E] [NumberField E] := Free.ChooseBasisIndex ℤ (𝓞 E)

theorem basis_mem_dual (i : IntegersIdx E) : (integralBasis E).traceDual i ∈ dualRing E := by
  have he : (1 : Submodule (𝓞 E) E).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (integralBasis E)) := by
    ext
    rw [Submodule.restrictScalars_mem,Submodule.mem_one,mem_span_integralBasis]
    rfl
  change _ ∈ (dualRing E).restrictScalars ℤ
  rw [dualRing,Submodule.traceDual_span_of_basis ℤ _ (integralBasis E) he]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem delta_basis (g : Gal(E/ℚ)) :
    ∑ i, (integralBasis E).traceDual i * g (integralBasis E i) = if g = 1 then 1 else 0 := by
  let b := integralBasis E
  let A : Matrix (IntegersIdx E) Gal(E/ℚ) E := fun i σ => σ (b i)
  let B : Matrix Gal(E/ℚ) (IntegersIdx E) E := fun σ i => σ (b.traceDual i)
  have hc : Fintype.card (IntegersIdx E) = Fintype.card Gal(E/ℚ) := by
    rw [show Fintype.card Gal(E/ℚ) = finrank ℚ E by rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank],finrank_eq_card_basis b]
  have he : A*B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [A,B,← map_mul,← trace_eq_sum_automorphisms,b.trace_mul_traceDual]
    split <;> simp
  have he' := (Matrix.mul_eq_one_comm_of_card_eq _ _ E hc).mp he
  have h := congrArg (fun C : Matrix Gal(E/ℚ) Gal(E/ℚ) E => C 1 g) he'
  change (B*A) 1 g = (1 : Matrix Gal(E/ℚ) Gal(E/ℚ) E) 1 g at h
  rw [Matrix.mul_apply,Matrix.one_apply,show (1:Gal(E/ℚ)) = g ↔ g = 1 from eq_comm] at h
  exact h

theorem delta_integral {x : 𝓞 E} (hx : x ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ c : IntegersIdx E → 𝓞 E, ∀ g : Gal(E/ℚ),
      ∑ i, c i * (g • RingOfIntegers.basis E i) = if g = 1 then x else 0 := by
  have hh (i : IntegersIdx E) :
      ∃ y : 𝓞 E, (y:E) = x * (integralBasis E).traceDual i :=
    Submodule.mem_one.mp (mem_different.mp hx _ (basis_mem_dual i))
  choose c hc using hh
  refine ⟨c,fun g => RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 E) E (∑ i, c i * (g • RingOfIntegers.basis E i)) = _
  rw [map_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [map_mul,show algebraMap (𝓞 E) E (c i) = _ from hc i,mul_assoc]
  rw [← mul_sum]
  have hei (i : IntegersIdx E) : algebraMap (𝓞 E) E (g • RingOfIntegers.basis E i) = g (integralBasis E i) := by
    rw [integralBasis_apply]
    rfl
  simp_rw [hei]
  rw [delta_basis]
  split <;> simp

theorem traced_product (s : Finset Gal(E/ℚ)) (a : Gal(E/ℚ) → 𝓞 E) (z : E)
    (hz : z ∈ dualRing E) :
    (∑ g : Gal(E/ℚ), (∏ σ ∈ s, (g (a σ) - σ (a σ))) * g z) ∈ (1 : Submodule (𝓞 E) E) := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [prod_empty,one_mul,← trace_eq_sum_automorphisms]
    have h := Submodule.mem_traceDual.mp hz 1 (Submodule.one_le.mp le_rfl)
    rw [traceForm_apply,mul_one] at h
    obtain ⟨m,hm⟩ := h
    rw [Submodule.mem_one,← hm]
    exact ⟨m,by simp⟩
  | @insert σ s hs ih =>
    have h1 := ih ((a σ:E) * z) ((dualRing E).smul_mem (a σ) hz)
    have h2 := (1 : Submodule (𝓞 E) E).smul_mem (σ • a σ) (ih z hz)
    have he (g : Gal(E/ℚ)) :
        (∏ τ ∈ insert σ s, (g (a τ) - τ (a τ))) * g z =
        (∏ τ ∈ s, (g (a τ) - τ (a τ))) * g ((a σ:E) * z) -
        σ (a σ) * ((∏ τ ∈ s, (g (a τ) - τ (a τ))) * g z) := by
      rw [prod_insert hs,map_mul]
      ring
    simp only [he,sum_sub_distrib,← mul_sum]
    exact Submodule.sub_mem _ h1 h2

theorem product_different (a : Gal(E/ℚ) → 𝓞 E) :
    (∏ σ ∈ univ.erase (1 : Gal(E/ℚ)), (a σ - σ • a σ)) ∈ differentIdeal ℤ (𝓞 E) := by
  rw [mem_different]
  intro z hz
  have he := traced_product (univ.erase 1) a z hz
  rw [sum_eq_single (1 : Gal(E/ℚ))] at he
  · change algebraMap (𝓞 E) E (∏ σ ∈ univ.erase (1 : Gal(E/ℚ)), (a σ - σ • a σ)) * z ∈ _
    simp only [map_prod,map_sub]
    exact he
  · intro g _ hg
    rw [prod_eq_zero (mem_erase.mpr ⟨hg,mem_univ g⟩) (sub_self _),zero_mul]
  · simp

end
end Erdos137.Price
#print axioms Erdos137.Price.delta_integral

#print axioms Erdos137.Price.product_different
