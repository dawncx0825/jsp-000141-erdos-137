import PriceBatch
namespace Erdos137.Price
open NumberField Erdos137.Relative Erdos364.Relative Finset Module Scalar Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2) (v : FinPlace E)
  {r : ℕ} (hr : 3 ≤ r)

include hr in
theorem principal_sum (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (l : Branch E r) :
    (∑ i, principalOrder hF v N X ht ht' l i) =
      (2*N+1) * meanOrder v X (2*N) t l := by
  simp only [principalOrder,selected_seed hF v hr N X hX ht ht',sum_add_distrib,seed_sum,
    sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  rw [← Nat.mul_add,startOrder,Nat.add_sub_of_le (core_le v hr (F:=F) (2*N) hX ht l)]

include hr in
theorem principal_total (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    depthSum (principalOrder hF v (r:=r) N X ht ht') =
      (2*N+1) * ∑ l : Branch E r, marks v r X t (traceRow (2*N)) l := by
  simp only [depthSum,principal_sum hF v hr N X hX ht ht',← mul_sum]
  rfl

include hr in
theorem principal_bound (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    depthSum (principalOrder hF v (r:=r) N X ht ht') ≤
      (2*N+1) * (Fintype.card (Branch E r) * (2*N*8)) := by
  rw [principal_total hF v hr N X hX ht ht']
  refine Nat.mul_le_mul_left _ ?_
  rw [show Fintype.card (Branch E r) * (2*N*8) = ∑ _ : Branch E r, 2*N*8 by simp]
  refine sum_le_sum fun l _ => ?_
  change meanOrder v X (2*N) t l ≤ _
  rw [mean_value v l _ _ ht]
  split
  · exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 9)))
  exact Nat.zero_le _
end
end Erdos137.Price
#print axioms Erdos137.Price.principal_total
#print axioms Erdos137.Price.principal_bound
