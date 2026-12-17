import PriceFrob

namespace Erdos137.Price
open NumberField Finset
open scoped Classical Pointwise
noncomputable section

variable {E : Type} [Field E] [NumberField E]
  (P : Ideal (𝓞 E)) [hP : P.IsMaximal] [Finite (𝓞 E ⧸ P)]

theorem lift_residue (x : 𝓞 E) (n : ℕ) :
    ∃ b : 𝓞 E, x - b ∈ P ∧ ∀ σ : inertia P, σ.val • b - b ∈ P^n := by
  let _ := Fintype.ofFinite (𝓞 E ⧸ P)
  let _ := Ideal.Quotient.field P
  let q := Fintype.card (𝓞 E ⧸ P)
  induction n with
  | zero =>
    exact ⟨x,by simp,fun σ => by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,hs⟩ := ih
    refine ⟨b^q,?_,fun σ => ?_⟩
    · rw [← Ideal.Quotient.eq,map_pow,FiniteField.pow_card]
      exact Ideal.Quotient.eq.mpr hb
    · rw [smul_pow',← (Commute.all (σ.val • b) b).mul_geom_sum₂,pow_succ]
      refine Ideal.mul_mem_mul (hs σ) ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
      have he : Ideal.Quotient.mk P (σ.val • b) = Ideal.Quotient.mk P b :=
        Ideal.Quotient.eq.mpr (σ.property b)
      simp only [map_mul,map_pow,he,← pow_add]
      trans ∑ _ ∈ range q, Ideal.Quotient.mk P b ^ (q-1)
      · exact sum_congr rfl fun i hi => by rw [Nat.add_sub_of_le (show i ≤ q-1 by
          have := mem_range.mp hi
          omega)]
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_card_eq_zero,zero_mul]

omit [Finite (𝓞 E ⧸ P)] in
theorem divide_param {w : 𝓞 E} (hw : multiplicity P (Ideal.span {w}) = 1)
    {x : 𝓞 E} (hx : x ∈ P) (n : ℕ) : ∃ y : 𝓞 E, x - w*y ∈ P^(n+1) := by
  have hf : FiniteMultiplicity P (Ideal.span {w}) := by
    by_contra h
    rw [multiplicity_eq_zero_of_not_finiteMultiplicity h] at hw
    contradiction
  obtain ⟨J,hJ⟩ := (dvd_iff_multiplicity_pos hf).mp (by omega : 0 < multiplicity P (Ideal.span {w}))
  have ht : J ⊔ P = ⊤ := by
    apply (Ideal.isMaximal_def.mp hP).2
    refine lt_of_le_of_ne le_sup_right ?_
    intro h
    have hd : P ∣ J := Ideal.dvd_iff_le.mpr (h.symm ▸ le_sup_left)
    exact hf.not_pow_dvd_of_multiplicity_lt (show multiplicity P (Ideal.span {w}) < 2 by omega)
      (by rw [hJ,pow_two]; exact mul_dvd_mul_left P hd)
  have he : Ideal.span {w} ⊔ P^(n+1) = P := by
    rw [hJ,pow_succ',← Ideal.mul_sup,Ideal.sup_pow_eq_top ht,Ideal.mul_top]
  rw [← he,Submodule.mem_sup] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
  exact ⟨y,by simpa using hb⟩

open Polynomial
theorem approx_param {w : 𝓞 E} (hw : multiplicity P (Ideal.span {w}) = 1)
    (x : 𝓞 E) (n : ℕ) :
    ∃ F : (𝓞 E)[X], ∀ σ : inertia P, σ.val • x - F.eval (σ.val • w) ∈ P^n := by
  have hd := pow_multiplicity_dvd P (Ideal.span {w})
  rw [hw,pow_one,Ideal.dvd_iff_le,Ideal.span_le,Set.singleton_subset_iff,SetLike.mem_coe] at hd
  induction n generalizing x with
  | zero => exact ⟨0,fun σ => by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,hs⟩ := lift_residue P x (n+1)
    obtain ⟨y,hy⟩ := divide_param P hw hb n
    obtain ⟨F,hF⟩ := ih y
    refine ⟨C b + X*F,fun σ => ?_⟩
    have hP' : σ.val • P = P := P.inertia_le_stabilizer σ.property
    have h1 := Ideal.smul_mem_pointwise_smul σ.val _ _ hy
    have h2 := Ideal.smul_mem_pointwise_smul σ.val _ _ hd
    rw [smul_pow',hP',smul_sub,smul_sub,smul_mul'] at h1
    rw [hP'] at h2
    have h3 := Ideal.mul_mem_mul h2 (hF σ)
    rw [← pow_succ'] at h3
    rw [eval_add,eval_C,eval_mul,eval_X]
    convert (P^(n+1)).add_mem ((P^(n+1)).add_mem h1 (hs σ)) h3 using 1
    ring

end
end Erdos137.Price
#print axioms Erdos137.Price.lift_residue
#print axioms Erdos137.Price.divide_param

#print axioms Erdos137.Price.approx_param
