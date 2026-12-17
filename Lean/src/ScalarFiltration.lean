import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.BigOperators.Fin

/- The common flag in S §9.4. For one slot and one level L, the j-th
leading piece is the image of L ∩ F(j+1) in U/F(j). -/
namespace Erdos137.Scalar
open Module Submodule Finset
noncomputable section
variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

def piece (F : ℕ → Submodule K U) (L : Submodule K U) (j : ℕ) :=
  (L ⊓ F (j+1)).map (F j).mkQ

theorem piece_mono (F : ℕ → Submodule K U) (j : ℕ) {L L' : Submodule K U}
    (h : L ≤ L') : piece F L j ≤ piece F L' j :=
  map_mono (inf_le_inf_right _ h)

theorem piece_lift (F : ℕ → Submodule K U) (L : Submodule K U) (j : ℕ)
    {x : U ⧸ F j} (hx : x ∈ piece F L j) :
    ∃ y : U, y ∈ L ∧ y ∈ F (j+1) ∧ (F j).mkQ y = x := by
  obtain ⟨y,⟨hy,hf⟩,he⟩ := hx
  exact ⟨y,hy,hf,he⟩

variable [FiniteDimensional K U]

theorem piece_dim (F : ℕ → Submodule K U) (L : Submodule K U) (j : ℕ)
    (hj : F j ≤ F (j+1)) :
    finrank K (piece F L j) + finrank K ↥(L ⊓ F j) = finrank K ↥(L ⊓ F (j+1)) := by
  let W := L ⊓ F (j+1)
  have he := ((F j).mkQ.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    Submodule.ker_mkQ,← Submodule.finrank_map_subtype_eq W,map_comap_subtype] at he
  have hw : W ⊓ F j = L ⊓ F j := by rw [show W = _ from rfl,inf_assoc,inf_eq_right.mpr hj]
  rw [hw] at he
  exact he

theorem sum_piece_dim (F : ℕ → Submodule K U) (L : Submodule K U) (r : ℕ)
    (hz : F 0 = ⊥) (hm : ∀ j < r, F j ≤ F (j+1)) :
    ∑ j ∈ range r, finrank K (piece F L j) = finrank K ↥(L ⊓ F r) := by
  induction r with
  | zero => rw [hz,inf_bot_eq]; simp
  | succ r ih =>
    rw [sum_range_succ,ih (fun j hj => hm j (by omega)),add_comm]
    exact piece_dim F L _ (hm r (by omega))

/-- Leading bases can be lifted by any representatives lying in the
correct level. The result is simultaneously spanning and independent. -/
theorem lift_basis (F : ℕ → Submodule K U) (L : Submodule K U) (r : ℕ)
    (hz : F 0 = ⊥) (hm : ∀ j < r, F j ≤ F (j+1)) (ht : F r = ⊤)
    (ι : ℕ → Type*) [∀ j, Fintype (ι j)] (v : ∀ j, ι j → U)
    (hv : ∀ j < r, ∀ i, v j i ∈ L ⊓ F (j+1))
    (hb : ∀ j < r, span K (Set.range ((F j).mkQ ∘ v j)) = piece F L j)
    (hli : ∀ j < r, LinearIndependent K ((F j).mkQ ∘ v j)) :
    let w : (Σ j : Fin r, ι j.val) → U := fun p => v p.1.val p.2
    span K (Set.range w) = L ∧ LinearIndependent K w := by
  intro w
  have hs : span K (Set.range w) ≤ L := by
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact (hv _ p.1.isLt p.2).1
  have hl (m : ℕ) (hmr : m ≤ r) : L ⊓ F m ≤ span K (Set.range w) := by
    induction m with
    | zero => simp [hz]
    | succ j ih =>
      have hj : j < r := hmr
      have hs' : span K (Set.range (v j)) ≤ L ⊓ span K (Set.range w) := by
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact ⟨(hv j hj i).1,subset_span ⟨⟨⟨j,hj⟩,i⟩,rfl⟩⟩
      intro x hx
      have hx' : (F j).mkQ x ∈ (span K (Set.range (v j))).map (F j).mkQ := by
        rw [Submodule.map_span,← Set.range_comp,hb j hj]
        exact ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy⟩ := hx'
      have hxy' : x-y ∈ F j := by
        rw [← Submodule.ker_mkQ (F j),LinearMap.mem_ker,map_sub,hxy,sub_self]
      have hmem := ih (by omega) (show x-y ∈ L ⊓ F j from
        ⟨L.sub_mem hx.1 (hs' hy).1,hxy'⟩)
      exact sub_add_cancel x y ▸ (span K (Set.range w)).add_mem hmem (hs' hy).2
  have he : span K (Set.range w) = L := le_antisymm hs (by simpa [ht] using hl r le_rfl)
  refine ⟨he,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  change Fintype.card (Σ j : Fin r, ι j.val) = finrank K ↥(span K (Set.range w))
  rw [he,Fintype.card_sigma,Fin.sum_univ_eq_sum_range (fun j => Fintype.card (ι j))]
  have hc (j : ℕ) (hj : j ∈ range r) : Fintype.card (ι j) = finrank K (piece F L j) := by
    rw [← hb j (mem_range.mp hj),finrank_span_eq_card (hli j (mem_range.mp hj))]
  rw [sum_congr rfl hc,sum_piece_dim F L r hz hm,ht,inf_top_eq]

end
end Erdos137.Scalar
