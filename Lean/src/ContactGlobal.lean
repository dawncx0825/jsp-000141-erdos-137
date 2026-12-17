import ContactSupport

namespace Erdos137.Relative
open NumberField Real Finset Module Erdos364.Relative OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)
  {D : ∀ p, LocalPair F E p} {z : Fin 2 → 𝓞 E} {f : FinPlace E → Flag F}
  (X : ∀ v, Selected v (D v.resPrime) z (f v))

include hr hF in
theorem finite_packet (extra : Finset (FinPlace E))
    (hv : ∀ v, atPivot n v ≤ (X v).volume) :
    ∃ T : Finset (FinPlace E), extra ⊆ T ∧ baseSupport E n ⊆ T ∧
    ∀ S : Finset (FinPlace E), T ⊆ S →
      finrank F E * (pivotSum E n + deltaMass E) ≤
        (∑ v ∈ S, v.place.weight * (X v).pivot) ∧
      (∑ v ∈ S, v.place.weight * (D v.resPrime).cut (emb v 1)) ≤
        finrank F E * (contactSum E n + deltaMass E) ∧
      ∀ m, Scalar.index m * (finrank F E * (pivotSum E n + deltaMass E) -
          finrank F E * (contactSum E n + deltaMass E)/2) ≤
        ∑ v ∈ S, v.place.weight * (X v).net m := by
  obtain ⟨T,he,ht,hd⟩ := finite_support F E n hF extra
  refine ⟨T,he,ht,fun S hS => ?_⟩
  have hs := ht.trans hS
  have hp : finrank F E * (pivotSum E n + deltaMass E) ≤
      ∑ v ∈ S, v.place.weight * (X v).pivot := by
    rw [mul_add,← hd S hS,← extended_pivot hs,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (hv v) (Nat.cast_nonneg _)) _) v.place.weight_pos.le
  have hc : (∑ v ∈ S, v.place.weight * (D v.resPrime).cut (emb v 1)) ≤
      finrank F E * (contactSum E n + deltaMass E) := by
    rw [mul_add,← hd S hS,← extended_cut hs,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (LocalPair.cut_le hr hF _ _) v.place.weight_pos.le
  refine ⟨hp,hc,fun m => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hp (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2)))
    (by unfold Scalar.index; positivity : 0 ≤ Scalar.index m))
  rw [sum_div,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun v _ => by rw [Selected.net_eq]; exact le_of_eq (by ring)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.finite_packet
