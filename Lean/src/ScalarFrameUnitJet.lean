import ScalarFrameJet

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section

variable {E I : Type} {n : ℕ} [Field E] [NumberField E]
  [Fintype I] [DecidableEq I] (M : Matrix I I (𝓞 E)) (hm : IsUnit M)
  (e : Fin n ≃ I)

include hm in
theorem chart :
    ∃ T : (Fin n → E) ≃ₗ[E] (I → E), ∀ i, T (Pi.single i (1:E)) =
      liftRows (algebraMap (𝓞 E) E) (M (e i)) := by
  let f := (algebraMap (𝓞 E) E)
  let b := fun i => liftRows f (M (e i))
  have hb : LinearIndependent E b :=
    (Matrix.linearIndependent_rows_of_isUnit (hm.map f.mapMatrix)).comp e e.injective
  have hc : Fintype.card (Fin n) = finrank E (I → E) :=
    (Fintype.card_congr e).trans (Module.finrank_fintype_fun_eq_card E).symm
  let v := basisOfLinearIndependentOfCardEqFinrank' b hb hc
  refine ⟨v.equivFun.symm,fun i => ?_⟩
  rw [Basis.equivFun_symm_apply,sum_eq_single i]
  · simp [v,b,f]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  simp

def selectors (E : Type) [Field E] [NumberField E] (q : I → ℕ) (k : ℕ) : Set (I → 𝓞 E) :=
  Set.range (fun i : {i // k ≤ q i} => Pi.single i.val 1)

omit [Fintype I] in
theorem selectors_anti (q : I → ℕ) : Antitone (selectors E q) := by
  rintro k l h _ ⟨i,rfl⟩
  exact ⟨⟨i.val,h.trans i.property⟩,rfl⟩

omit [Fintype I] in
theorem selectors_bound (q : I → ℕ) {k : ℕ} {x : I → 𝓞 E} (hx : x ∈ selectors E q k)
    (v : E →ₐ[ℚ] ℂ) (j : I) : ‖v (x j:E)‖ ≤ 1 := by
  obtain ⟨i,rfl⟩ := hx
  by_cases h : j = i.val
  · simp [h]
  simp [Pi.single_eq_of_ne h]

include hm in
theorem jet_unit [IsGalois ℚ E] (q : I → ℕ) (N : ℕ) (i : Fin n)
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ k (v : E →ₐ[ℚ] ℂ) j, ‖v (M k j:E)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (h : (2*B)^(3^(Fintype.card I)*finrank ℚ E) < p) (L : ℕ) :
    ∃ k ≤ N, pivotSum (fun j => M (e j)) (selectors E q) N i = k ∧
      (0 < k → ∃ x ∈ span (𝓞 E) (selectors E q k ∪ initial (fun j => M (e j)) i.val),
        ∃ z : I → 𝓞 E, M (e i) = x + (p:𝓞 E)^L • z) := by
  obtain ⟨T,hT⟩ := chart M hm e
  refine jet_reduction T _ hT _ N i (selectors_anti q) hb ?_ hp h L
  rintro x (hx|⟨j,rfl⟩) v s
  · exact (selectors_bound q hx v s).trans hb
  exact hu _ _ _

end
end Erdos137.Scalar.Frame.Polar
