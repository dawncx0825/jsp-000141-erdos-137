import GeomDeviceRun

/- The local polynomial ring embeds into the full arena. These
   lemmas allow arbitrary changes of variables preserving scores
   after division by the zoom. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal Gauss MvPolynomial
open scoped Classical
variable {α β K F : Type} [Field K] [Field F]
    {P : MvPolynomial α K} {s : ℝ} {w : α → ℝ} {z : β → ℝ}

theorem High.embed (h : High w s P) (e : K →+* F) :
    High w s (MvPolynomial.map e P) :=
  h.preserve (support_map_subset e P)

theorem High.scale (h : High w s P) (f : α → β) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ a, z (f a) = w a / b) : High z (s/b) (rename f P) := by
  intro d hd
  by_contra he
  apply mem_support_iff.mp hd
  apply coeff_rename_eq_zero
  intro u hu
  apply notMem_support_iff.mp
  intro hp
  apply he
  refine (div_le_div_of_nonneg_right (h u hp) hb).trans_eq ?_
  subst d
  change (u.sum (fun i n => (n : ℝ) * w i))/b =
    (Finsupp.mapDomain f u).sum (fun i n => (n : ℝ) * z i)
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [Finsupp.sum,hf,mul_div_assoc,Finset.sum_div]

theorem integral_map (h : P ∈ intPoly α K) (e : K →+* F) :
    MvPolynomial.map e P ∈ intPoly α F := by
  let f : (integralClosure ℤ K).toSubring →+* (integralClosure ℤ F).toSubring :=
    RingHom.codRestrict (e.comp (integralClosure ℤ K).toSubring.subtype)
      _ (fun x => x.property.map e.toIntAlgHom)
  obtain ⟨Q,rfl⟩ := h
  refine ⟨MvPolynomial.map f Q,?_⟩
  rw [MvPolynomial.map_map,MvPolynomial.map_map]
  rfl

theorem integral_rename (h : P ∈ intPoly α K) (f : α → β) :
    rename f P ∈ intPoly β K := by
  obtain ⟨Q,rfl⟩ := h
  exact ⟨rename f Q,map_rename _ _ _⟩

namespace Newton
theorem specialize_map (e : K →+* F) (P : MvPolynomial (Option α) K) :
    specialize (MvPolynomial.map e P) = MvPolynomial.map e (specialize P) := by
  apply DFunLike.congr_fun (f := (specialize (ν := α) (A := F)).comp (MvPolynomial.map e))
    (g := (MvPolynomial.map e).comp specialize) _ P
  apply MvPolynomial.ringHom_ext
  · simp [specialize]
  · rintro (_|a) <;> simp [specialize,coord]

theorem specialize_rename (f : α → β) (P : MvPolynomial (Option α) K) :
    specialize (rename (Option.map f) P) = rename f (specialize P) := by
  apply DFunLike.congr_fun
    (f := (specialize (ν := β) (A := K)).comp (rename (Option.map f)).toRingHom)
    (g := (rename f).toRingHom.comp specialize) _ P
  apply MvPolynomial.ringHom_ext
  · simp [specialize]
  · rintro (_|a) <;> simp [specialize,coord]

end Newton
end Erdos137.Relative
#print axioms Erdos137.Relative.High.scale
#print axioms Erdos137.Relative.integral_map
#print axioms Erdos137.Relative.Newton.specialize_rename
