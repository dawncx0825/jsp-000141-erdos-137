import PriceRouted

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [Fintype I] {s k : ℕ} {m : I → ℕ}
  (A : ∀ i, Tube E s (m i) k) (R : (Fin s → E) ≃ₗ[E] (Fin s → E))
  (L : I → ℕ) (V U : Whole m k → ℕ) (M₀ : Fin s → ℕ)

def pricedRoute :=
  letI := reading (position m k L) (pos_injective L) s
  let d := Sum.elim M₀ U
  ∃ (x : Fin s ⊕ Whole m k → Whole m k → E) (f : ℕ → E),
    (∀ j, d j = 0 → x j = 0) ∧
    (∀ j, 0 < d j → First j (inspectRow A R (x j))) ∧
    ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut V d b (obsMatrix A R) (fun i => x i.val) ((f b)^2)

theorem road_price (hr : ∀ h, 0 < h → Road A R V (Sum.elim M₀ U) L h)
    (hc : ∀ j, (∑ i, (Erdos137.Up.level j (V i) - Erdos137.Up.level j (U i))) =
      ∑ i, Erdos137.Up.level j (M₀ i)) :
    pricedRoute A R L V U M₀ := by
  letI := reading (position m k L) (pos_injective L) s
  have ha (b : ℕ) (hb : 0 < b) : Routed V (Sum.elim M₀ U) b (fun z => z ᵥ* obsMatrix A R) := by
    simp_rw [inspectRow_eq]
    exact (hr b hb).route
  obtain ⟨x,f,hz,hf,he⟩ := Erdos137.Price.routed_cut V (Sum.elim M₀ U) (obsMatrix A R)
    ha (fun b hb => by
      cases b with
      | zero => exact (Nat.lt_irrefl _ hb).elim
      | succ j => exact count_pair V U M₀ j (hc j))
  refine ⟨x,f,hz,?_,he⟩
  intro j hj
  rw [← inspectRow_eq]
  exact hf j hj

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.road_price
