import UpEdgeBill
import UpPool

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Real Filter Erdos137.Price
open Erdos137.Relative.Joint
open scoped Classical BigOperators Topology
noncomputable section

variable {E : Type} [Field E] [NumberField E]

theorem edges_mono (J : Pieces E) (p : Padding) {R S : ℝ} (h : R ≤ S) :
    edges J p R ≤ edges J p S := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (p.mono h) ?_
  exact add_nonneg (one_div_nonneg.mpr (mul_pos p.pos (J.band j).pos).le)
    (one_div_nonneg.mpr (J.band j).hi_pos.le)

variable {X : Type} {A : Env X} [Finite X]
  {I : Type} [Fintype I] {t κ : ℝ} (m : Mesh t) (W : I → Actual E)
  (c : I → ℝ) (hc : ∀ i, 0 < c i) (hk : 0 < κ)
  {b : ℕ} (hb : 0 < b) {ω : I → ℝ} (C : ∀ i, Current E A b (ω i))
  (H : ℝ) {Y : I → ℝ} (hy : ∀ i, 0 ≤ Y i) (p : Padding) (rest : Test E A)

theorem pool_rest {d R w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hω : ∀ i, ω i ≤ w)
    (hr : ∀ i, (C i).square ≤ (Y i)^2)
    (hs : ∀ i, log (1+(Y i)^2*b)/2 ≤ R)
    (he : ∀ (i : I) (hi : live m W i), edges (m.pieces (W i) hi (hc i)) p R ≤ d) :
    κ * (pool m W c C H p rest hc hk hb hy).rest.fee ≤
      κ * rest.fee + Fintype.card I * (w*b*d) := by
  simp only [pool,catalog,map_add,map_sum,mul_add,mul_sum]
  apply add_le_add le_rfl
  let F := {i // live m W i}
  trans ∑ _ : F, w*b*d
  · refine sum_le_sum fun i _ => ?_
    have hw' : 0 < ω i := ((C i).I ⟨0,hb⟩).mass_pos.trans_eq ((C i).mass _)
    refine (edge_batch (C i) p H m (W i) i.property hb (hc i) hk (hy i) (hr i)).trans ?_
    exact (mul_le_mul_of_nonneg_left ((edges_mono _ p (hs i)).trans (he i i.property))
        (mul_nonneg hw'.le (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hω i) (Nat.cast_nonneg _)) hd)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun i : F => i.val) Subtype.val_injective))
      (by positivity)

omit [Finite X] in
theorem all_edges {β : Type} {f : Filter β} (q : β → Padding) (R : β → ℝ)
    (hz : Tendsto (fun a => (q a).z) f (𝓝 1))
    (hr : Tendsto (fun a => (1-(q a).z)*R a) f (𝓝 0))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in f, ∀ i (hi : live m W i), edges (m.pieces (W i) hi (hc i)) (q a) (R a) ≤ d := by
  apply eventually_all.mpr
  intro i
  by_cases h : live m W i
  · filter_upwards [(edges_zero (m.pieces (W i) h (hc i)) q R hz hr).eventually
      (gt_mem_nhds hd)] with a ha
    exact fun _ => le_of_lt ha
  · exact Eventually.of_forall fun _ hi => False.elim (h hi)

end
end Erdos137.Up
#print axioms Erdos137.Up.pool_rest
#print axioms Erdos137.Up.all_edges
