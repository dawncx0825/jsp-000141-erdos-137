import ScalarPath

/- Index a common flag from bottom to top, retaining the actual maps
to V and the given order of the leaves. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def leafAt (xs : List (S → Submodule K V)) (j : ℕ) :=
  xs.reverse[j]?.getD (fun _ => ⊥)

theorem Path.indexed {L : S → Submodule K U} {A B : Submodule K U}
    {xs : List (S → Submodule K V)} (p : Path L A B xs) :
    ∃ F : ℕ → Submodule K U, ∃ f : ℕ → U →ₗ[K] V, F 0 = B ∧ F xs.length = A ∧
      ∀ (j : ℕ) (_hj : j < xs.length), (∀ v, ∃ x ∈ F (j+1), f j x = v) ∧
        F (j+1) ⊓ ker (f j) = F j ∧
        ∀ s, (F (j+1) ⊓ L s).map (f j) = leafAt xs j s := by
  induction p with
  | nil A => exact ⟨fun _ => A,fun _ => 0,rfl,rfl,by simp⟩
  | @cons A B C X xs g h hB hX _ ih =>
    obtain ⟨F,f,h0,hF,hf⟩ := ih
    refine ⟨fun i => if i ≤ xs.length then F i else A,
      fun i => if i < xs.length then f i else g,by simp [h0],by simp,?_⟩
    intro j hj
    rw [List.length_cons] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · simp only [ite_eq_left hlt,ite_eq_left (Nat.succ_le_of_lt hlt),ite_eq_left hlt.le,
        leafAt,List.reverse_cons,List.getElem?_append_left (show j < xs.reverse.length by simpa using hlt)]
      exact hf j hlt
    · simp only [Nat.lt_irrefl,ite_false,Nat.not_succ_le_self,le_refl,ite_true,hF,
        leafAt,List.reverse_cons,List.getElem?_append_right (show xs.reverse.length ≤ xs.length by simp),
        List.length_reverse,Nat.sub_self,List.getElem?_cons_zero]
      exact ⟨h,hB,hX⟩

variable [FiniteDimensional K U]

theorem layer_lift {F L : ℕ → Submodule K U} {j : ℕ} {f : U →ₗ[K] V}
    (hf : F (j+1) ⊓ ker f = F j) {I : Type} [Fintype I] {w : I → U} {m : ℕ}
    (hw : ∀ i, w i ∈ L m ⊓ F (j+1))
    (hs : span K (Set.range (f ∘ w)) = (F (j+1) ⊓ L m).map f)
    (hi : LinearIndependent K (f ∘ w)) :
    span K (Set.range ((F j).mkQ ∘ w)) = piece F (L m) j ∧
      LinearIndependent K ((F j).mkQ ∘ w) := by
  have hj : F j ≤ F (j+1) := hf ▸ inf_le_left
  have hp := piece_dim F (L m) j hj
  let W := F (j+1) ⊓ L m
  have he := (f.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq W,map_comap_subtype] at he
  have hk : W ⊓ ker f = L m ⊓ F j := by
    unfold W
    rw [inf_comm (F (j+1)),inf_assoc,hf]
  rw [hk,show W = F (j+1) ⊓ L m from rfl,← hs,finrank_span_eq_card hi,inf_comm (F (j+1))] at he
  have hc : Fintype.card I = finrank K (piece F (L m) j) := by omega
  have hl : span K (Set.range ((F j).mkQ ∘ w)) = piece F (L m) j := by
    rw [Set.range_comp,← Submodule.map_span]
    apply le_antisymm
    · apply Submodule.map_mono
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hw i
    · rintro _ ⟨x,hx,rfl⟩
      rw [Set.range_comp,← Submodule.map_span] at hs
      obtain ⟨y,hy,hyx⟩ := (show f x ∈ (span K (Set.range w)).map f by
        rw [hs]; exact ⟨x,⟨hx.2,hx.1⟩,rfl⟩)
      have hy' : y ∈ F (j+1) := (span_le.mpr (by
        rintro _ ⟨i,rfl⟩
        exact (hw i).2) : span K (Set.range w) ≤ F (j+1)) hy
      have hmem : y-x ∈ F j := by
        rw [← hf]
        exact ⟨sub_mem hy' hx.2,show f (y-x) = 0 by rw [map_sub,hyx,sub_self]⟩
      rw [← Submodule.ker_mkQ (F j),LinearMap.mem_ker,map_sub,sub_eq_zero] at hmem
      exact ⟨y,hy,hmem⟩
  refine ⟨hl,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  change Fintype.card I = finrank K (span K (Set.range ((F j).mkQ ∘ w)))
  rw [hl,hc]

end
end Erdos137.Scalar
