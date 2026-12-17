import ScalarFiltration
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.Fintype

/- A single lift for all levels and preservation of the complete multiset
of orders under a common filtration (S §9.4). -/
namespace Erdos137.Scalar
open Module Submodule Finset
noncomputable section
variable {K U I : Type*} [Field K] [AddCommGroup U] [Module K U]

def Adapted (L : ℕ → Submodule K U) (q : I → ℕ) (v : I → U) : Prop :=
  ∀ m, let y : {i // m ≤ q i} → U := fun i => v i.val
       span K (Set.range y) = L m ∧ LinearIndependent K y

theorem Adapted.mem {L : ℕ → Submodule K U} {q : I → ℕ} {v : I → U}
    (h : Adapted L q v) (i : I) : v i ∈ L (q i) := by
  rw [← (h (q i)).1]
  exact subset_span ⟨⟨i,le_rfl⟩,rfl⟩

theorem Adapted.count [Fintype I] {L : ℕ → Submodule K U} {q : I → ℕ} {v : I → U}
    (h : Adapted L q v) (m : ℕ) : #{i | m ≤ q i} = finrank K (L m) := by
  rw [← Fintype.card_subtype,← (h m).1,finrank_span_eq_card (h m).2]

variable [FiniteDimensional K U]

theorem lift_levels (F L : ℕ → Submodule K U) (r : ℕ)
    (hz : F 0 = ⊥) (hm : ∀ j < r, F j ≤ F (j+1)) (ht : F r = ⊤)
    (hl : Antitone L)
    (ι : ℕ → Type*) [∀ j, Fintype (ι j)] (q : ∀ j, ι j → ℕ)
    (v : ∀ j, ι j → U ⧸ F j)
    (hb : ∀ j < r, Adapted (fun m => piece F (L m) j) (q j) (v j)) :
    ∃ w : ∀ j, ι j → U,
      (∀ j < r, ∀ i, w j i ∈ L (q j i) ∧ w j i ∈ F (j+1) ∧ (F j).mkQ (w j i) = v j i) ∧
      ∀ m : ℕ,
        let y : (Σ j : Fin r, {i : ι j.val // m ≤ q j.val i}) → U :=
          fun p => w p.1.val p.2.val
        span K (Set.range y) = L m ∧ LinearIndependent K y := by
  have he (j : ℕ) (i : ι j) : ∃ x : U, j < r →
      x ∈ L (q j i) ∧ x ∈ F (j+1) ∧ (F j).mkQ x = v j i := by
    by_cases hj : j < r
    · obtain ⟨x,hx⟩ := piece_lift F (L (q j i)) j ((hb j hj).mem i)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose w hw using he
  refine ⟨w,fun j hj i => hw j i hj,?_⟩
  intro m
  let rows (j : ℕ) : {i : ι j // m ≤ q j i} → U := fun i => w j i.val
  have hr (j : ℕ) (hj : j < r) :
      (F j).mkQ ∘ rows j = fun i => v j i.val := funext fun i => (hw j i.val hj).2.2
  refine lift_basis F (L m) r hz hm ht _ rows ?_ ?_ ?_
  · intro j hj i
    exact ⟨hl i.property (hw j i.val hj).1,(hw j i.val hj).2.1⟩
  · intro j hj
    rw [hr j hj]
    exact (hb j hj m).1
  · intro j hj
    rw [hr j hj]
    exact (hb j hj m).2

theorem tail_count [Fintype I] (q : I → ℕ) (m : ℕ) :
    (univ.val.map q).count m + #{i | m+1 ≤ q i} = #{i | m ≤ q i} := by
  rw [Multiset.count_map,← Finset.filter_val]
  change #{i | m = q i} + _ = _
  have ha : ({i : I | m = q i} : Finset I) = ({i | m ≤ q i} : Finset I).filter (fun i => m = q i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    omega
  have hb : ({i : I | m+1 ≤ q i} : Finset I) =
      ({i | m ≤ q i} : Finset I).filter (fun i => ¬m = q i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [ha,hb,card_filter_add_card_filter_not]

theorem orders_preserved [Fintype I] (F L : ℕ → Submodule K U) (r : ℕ)
    (hz : F 0 = ⊥) (hm : ∀ j < r, F j ≤ F (j+1)) (ht : F r = ⊤)
    (p : I → ℕ) (u : I → U) (hu : Adapted L p u)
    (ι : ℕ → Type*) [∀ j, Fintype (ι j)] (q : ∀ j, ι j → ℕ)
    (v : ∀ j, ι j → U ⧸ F j)
    (hb : ∀ j < r, Adapted (fun m => piece F (L m) j) (q j) (v j)) :
    univ.val.map p = univ.val.map (fun s : Σ j : Fin r, ι j.val => q s.1.val s.2) := by
  let g := fun s : Σ j : Fin r, ι j.val => q s.1.val s.2
  have hc (m : ℕ) : #{i | m ≤ g i} = #{i | m ≤ p i} := by
    have hc' : (∑ i, if m ≤ g i then 1 else 0 : ℕ) = #{i | m ≤ g i} := by simp
    rw [hu.count,← hc',Fintype.sum_sigma]
    have h (j : Fin r) :
        (∑ i : ι j.val, if m ≤ g ⟨j,i⟩ then 1 else 0) = finrank K (piece F (L m) j.val) := by
      rw [sum_boole,Nat.cast_id]
      exact (hb j.val j.isLt).count m
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun j => finrank K (piece F (L m) j)),
      sum_piece_dim F (L m) r hz hm,ht,inf_top_eq]
  apply Multiset.ext.mpr
  intro m
  change (univ.val.map p).count m = (univ.val.map g).count m
  exact Nat.add_right_cancel (by rw [tail_count g m,hc,hc,tail_count p m] :
    (univ.val.map p).count m + #{i | m+1 ≤ g i} =
      (univ.val.map g).count m + #{i | m+1 ≤ g i})

end
end Erdos137.Scalar
