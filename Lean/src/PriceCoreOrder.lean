import PriceFirstFiber
namespace Erdos137.Price
open NumberField Erdos137.Relative Erdos364.Relative Finset Module Scalar Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2) (v : FinPlace E)
  {r : ℕ} (hr : 3 ≤ r)

def seedOrder (F : Type) [Field F] [NumberField F] [Algebra F E] (n : ℕ) (t : ℝ)
    (l : Branch E r) (i : Fin (n+1)) := i.val * core v hr F t l

omit [IsGalois F E] in
theorem seed_sum (N : ℕ) (t : ℝ) (l : Branch E r) :
    (∑ i, seedOrder v hr F (2*N) t l i) =
      Fintype.card (Fin (2*N+1)) * startOrder v hr (2*N) t F l := by
  have he : (∑ i : Fin (2*N+1), i.val) = (2*N+1)*N := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.add_sub_cancel,
      show (2*N+1)*(2*N) = 2*((2*N+1)*N) by ring,Nat.mul_div_cancel_left _ (by decide)]
  simp only [seedOrder,startOrder,← sum_mul,he,Fintype.card_fin,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.mul_assoc]

theorem selected_seed (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (l : Branch E r) (i : Fin (2*N+1)) :
    selectedOrder N X ((baseEquiv hF).symm l.2).2 (level_ge v ht ht' l.1.val) i =
      seedOrder v hr F (2*N) t l i +
        (meanOrder v X (2*N) t l - startOrder v hr (2*N) t F l) := by
  let u := (v.resPrime.val:ℝ)^l.1.val / t
  have hu : 1 ≤ u := level_ge v ht ht' _
  have hu' : 1/u = t/(v.resPrime.val:ℝ)^l.1.val := by simp [u]
  have hz := core_le v hr (F:=F) (2*N) hX ht l
  by_cases hx : u < X
  · let y := currentCell hu hx
    have hj := (mem_Ico.mp y.1.property).1
    have hb : (bandLevel (t/(v.resPrime.val:ℝ)^l.1.val)) = cellOrder y.1.val y.2 := by
      apply Nat.cast_injective (R:=ℝ)
      rw [← hu',bandLevel_eq,cell_value hj y.2 (inside_current hu hx)]
    have hc : core v hr F t l =
        if ((baseEquiv hF).symm l.2).2 then cellOrder y.1.val y.2 else 0 := by
      rw [core_eq hF v hr ht' l,hb]
    have hcap : core v hr F t l ≤ 2*(y.1.val%9) := by
      rw [hc];split
      · exact cell_order_le hj _
      omega
    rw [selectedOrder,dite_eq_left hx,seedOrder,startOrder]
    change clipped N (y.1.val%9) _ N N i = _
    rw [← hc,mean_value v l _ _ ht,ite_eq_left hx]
    rw [mean_value v l _ _ ht,ite_eq_left hx] at hz
    change clipped N (y.1.val%9) _ N N i =
      i.val * core v hr F t l + (2*N*(y.1.val%9) - 2*N/2 * core v hr F t l)
    change 2*N/2 * core v hr F t l ≤ 2*N*(y.1.val%9) at hz
    apply Nat.cast_injective (R:=ℝ)
    rw [clipped_final _ _ _ hcap,Nat.cast_add,Nat.cast_sub hz,Nat.mul_div_cancel_left _ (by decide)]
    unfold order centered
    push_cast
    ring
  have hc := core_le v hr (F:=F) 2 hX ht l
  rw [mean_value v l _ _ ht,ite_eq_right hx] at hc
  have hc' : core v hr F t l = 0 := by simpa using hc
  simp [selectedOrder,seedOrder,startOrder,hc',mean_value v l _ _ ht,show ¬(v.resPrime.val:ℝ)^l.1.val / t < X from hx]
end
end Erdos137.Price
#print axioms Erdos137.Price.selected_seed
