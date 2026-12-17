import UpTapBundle
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open Erdos137.Relative.Joint
namespace Bundle
variable {X : Type} {A : Env X} (Y : Bundle K I A)
  {J : Type} [Fintype J] (D' : Gal(K/ℚ) → J → Band)
  (M : Gal(K/ℚ) → J → Matrix I I K)
  (τ : Gal(K/ℚ) → J → ℝ) (hτ : ∀ σ j, 0 ≤ τ σ j)

def rows : Rows K A :=
  let e := (Fintype.equivFin (Gal(K/ℚ) × J × I)).symm
  { count := Fintype.card (Gal(K/ℚ) × J × I)
    W := fun i => Y.win (e i).1 (M (e i).1 (e i).2.1 (e i).2.2)
      (τ (e i).1 (e i).2.1) (hτ _ _)
    D := fun i => D' (e i).1 (e i).2.1
    top := fun _ => Y.top }

theorem rows_test (hk : 0 < κ) :
    (Y.rows D' M τ hτ).test hk =
      Y.tests (fun σ j => (D' σ j).scale κ hk) M τ hτ Y.top := by
  unfold Rows.test rows tests
  simp only
  rw [← Equiv.sum_comp (Fintype.equivFin (Gal(K/ℚ) × J × I))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]

variable [Finite X] [Nonempty X]
theorem bounded :
    ∃ C : ℝ, ∀ {J : Type} [Fintype J] (D' : Gal(K/ℚ) → J → Band)
      (M : Gal(K/ℚ) → J → Matrix I I K)
      (τ : Gal(K/ℚ) → J → ℝ) (hτ : ∀ σ j, 0 ≤ τ σ j),
      (∀ σ j (v : InfinitePlace K) i k, v (M σ j i k) ≤ exp (-(τ σ j))) →
      (Y.rows D' M τ hτ).Short C := by
  let f (p : X × Gal(K/ℚ) × (K →+* ℂ)) :=
    ∑ i, ‖p.2.2 ((p.2.1 • Y.y p.1 i : 𝓞 K) : K)‖
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨C,?_⟩
  intro J _ D' M τ hτ h i v a
  let e := (Fintype.equivFin (Gal(K/ℚ) × J × I)).symm
  let σ := (e i).1
  let j := (e i).2.1
  let x := M σ j (e i).2.2
  let w := Y.win σ x (τ σ j) (hτ σ j)
  change ‖v ((w.x a:K) / w.d)‖ ≤ exp (-(τ σ j)) * C
  unfold w
  rw [win_value,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self (a,σ,v))) (exp_pos _).le))
  unfold f
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [map_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h σ j (.mk v) (e i).2.2 k) (norm_nonneg _)

end Bundle
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Bundle.bounded
#print axioms Erdos137.Taps.Bundle.rows_test
