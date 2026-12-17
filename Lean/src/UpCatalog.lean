import UpEdgeCost

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice Finset NumberField Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

def edgeTest (B : Batch E A) (p : Padding) : Test E A :=
  ∑ i, ∑ j, p.extra
    (Win.marker (B.I i) _ ((B.typed i).post (act (B.J.label j))))
    (B.J.band j) (B.top i j)

theorem edge_pure (B : Batch E A) (p : Padding) : (edgeTest B p).Pure := by
  simp [edgeTest,Padding.extra,Test.Pure,Win.marker]

variable {I : Type} [Fintype I] (P : I → Prop)
  (G : {i // P i} → Batch E A) (p : Padding) (rest : Test E A)

def catalog : Plan E A where
  rest := rest + ∑ i, edgeTest (G i) p
  count := Fintype.card {i // P i}
  group i := G ((Fintype.equivFin _).symm i)

theorem catalog_pure (h : rest.Pure) : (catalog P G p rest).rest.Pure := by
  refine (Test.all_add ..).mpr ⟨h,?_⟩
  refine sum_induction _ (fun t : Test E A => t.Pure) (fun _ _ h₁ h₂ =>
    (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  exact fun i _ => edge_pure _ _

theorem show_catalog : (catalog P G p rest).test =
    rest + ∑ i, (edgeTest (G i) p + (G i).test) := by
  unfold Plan.test
  simp only [catalog,sum_add_distrib,add_assoc]
  erw [Equiv.sum_comp (Fintype.equivFin {i // P i}).symm (fun a => (G a).test)]

variable [Finite X]
theorem catalog_price (κ : ℝ) (f : ℕ → ℝ → ℝ) (F : I → ℝ)
    (hp : ∀ i, (G i).cost κ f = F i.val) (he : ∀ i, ¬ P i → F i = 0) :
    (catalog P G p rest).budget κ f =
      κ * rest.fee + (∑ i, κ * (edgeTest (G i) p).fee) + ∑ i, F i := by
  simp only [Plan.budget,catalog,map_add,map_sum,mul_add,mul_sum]
  erw [Equiv.sum_comp (Fintype.equivFin {i // P i}).symm (fun a => (G a).cost κ f)]
  simp_rw [hp]
  have h := Fintype.sum_subtype_add_sum_subtype P F
  rw [show (∑ i : {i // ¬ P i}, F i.val) = 0 from sum_eq_zero (fun i _ => he i i.property),
      add_zero] at h
  rw [h]

end
end Erdos137.Up
#print axioms Erdos137.Up.catalog_pure
#print axioms Erdos137.Up.show_catalog
#print axioms Erdos137.Up.catalog_price
