import UpJetRateMesh
import UpTensorRank
import UpTensorSum

namespace Erdos137.Price.D5
open Finset NumberField Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos137.Calibration
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
theorem transport_total {T : Type} [Fintype T] {n : ℕ} (e : Fin n ≃ T) (q : T → ℕ) :
    (∑ i, (transport (S:=ℕ) e q i : ℝ)) = ∑ j, (q j:ℝ) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type]
  simpa [transport] using Equiv.sum_comp e (fun j => (q j:ℝ))

variable {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))

set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun σ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j σ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s

theorem marked_order_le (a : slots₀) (i : Fin (rk+rk)) :
    meshOrder A.m q₀ e a i ≤ N₀ := by
  refine meshOrder_le _ _ _ _ ?_ a i
  intro σ x j
  rcases j with j|j
  · change A.orders j σ x ≤ N₀
    unfold Arrangement.orders
    exact (card_filter_le _ _).trans (le_of_eq card_univ)
  exact Nat.zero_le _

theorem marked_order_total (a : slots₀) :
    (∑ i, (meshOrder A.m q₀ e a i:ℝ)) = ∑ j, (A.orders j a.1 a.2:ℝ) := by
  unfold meshOrder
  rw [transport_total]
  simp [Fintype.sum_sum_type,outerOrder,graphOrder]

theorem marked_integral (j : J) :
    (∑ a : slots₀, (A.orders j a.1 a.2:ℝ)*(A.m.band a.2).len) =
      (packet hζ 1 t (V j)).B := by
  change _ = galLog 1 t (V j)
  rw [galLog,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [A.m.first_eq _ (A.entry j σ)]
  refine sum_congr rfl fun x _ => ?_
  rw [A.orders_spec j σ x (u:=x) ⟨le_rfl,A.m.lt _ x.property⟩]

theorem physical_total (L : Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E)) (hu : IsUnit L) :
    (∑ i, physicalJet A.m q₀ N₀ e L i) = ∑ j, (packet hζ 1 t (V j)).B := by
  simp only [← mesh_pivots,← marked_integral A]
  rw [sum_comm,sum_comm (f:=fun j (a : slots₀) => (A.orders j a.1 a.2:ℝ)*(A.m.band a.2).len)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,← sum_mul,pivot_total _ _ hu _ (marked_order_le A e a),marked_order_total]

theorem size_positive (b : J → ℝ) {δ : ℝ} (hδ : 0 < δ) (σ : E →+* ℂ) (i : Fin (rk+rk)) :
    0 < jointSizes (baseSizes E C₀ b σ ∘ e) δ i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective i
  rcases j with j|j
  · simp [jointSizes,baseSizes, Real.exp_pos]
  simpa [jointSizes] using hδ

theorem log_joint_total (b : J → ℝ) (δ : ℝ) (σ : E →+* ℂ) :
    (∑ i, Real.log (jointSizes (baseSizes E C₀ b σ ∘ e) δ i)) =
      (∑ j, b j) + rk * Real.log δ := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=rk) (n:=rk)),Fintype.sum_sum_type]
  simp only [jointSizes,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,
    Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Equiv.sum_comp e (fun i => Real.log (baseSizes E C₀ b σ i))]
  simp [Fintype.sum_sum_type,baseSizes]

theorem row_total (L : Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E)) (hu : IsUnit L)
    (b : J → ℝ) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    (∑ i, rowRate L (fun σ => jointSizes (baseSizes E C₀ b σ ∘ e) δ) B i) =
      ((rk+rk:ℕ):ℝ) * B + (Module.finrank ℚ E:ℝ) * ((∑ j, b j) + rk * Real.log δ) := by
  unfold Erdos137.Calibration.rowRate
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [gamma_all (m:=fun _ : Unit => rk+rk) (fun _ => L)
    (fun σ _ => jointSizes (baseSizes E C₀ b σ ∘ e) δ) () hu (size_positive e b hδ)]
  rw [sum_comm]
  simp only [log_joint_total,sum_const,card_univ,Embeddings.card,nsmul_eq_mul]

local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

theorem rate_total (L : Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E)) (hu : IsUnit L)
    (D₀ B : ℝ) :
    (∑ i, (rowRate L (fun σ => jointSizes (baseSizes E C₀ b₀ σ ∘ e) (Real.exp (-D₀))) B i -
        physicalJet A.m q₀ N₀ e L i)) =
      ((rk+rk:ℕ):ℝ)*B - rk*(Module.finrank ℚ E:ℝ)*D₀ := by
  rw [sum_sub_distrib,row_total e L hu b₀ (Real.exp_pos _),physical_total A e L hu,
    Real.log_exp,← sum_div,mul_add,mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne')]
  ring

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.marked_order_le
#print axioms Erdos137.Price.D5.physical_total
#print axioms Erdos137.Price.D5.row_total
#print axioms Erdos137.Price.D5.rate_total
