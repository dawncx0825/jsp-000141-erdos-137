import ScalarFramePolar

namespace Erdos137.Scalar.Frame.Polar
open Module Finset Submodule LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Field E] {n : ℕ}

def pivot (V : Submodule E (Fin n → E)) (i : Fin n) :=
  ∃ x ∈ V, x i = 1 ∧ ∀ j : Fin n, i.val+1 ≤ j.val → x j = 0

variable (V : Submodule E (Fin n → E))

theorem head_step (i : Fin n) :
    (if pivot V i then (1:ℝ) else 0) =
      dim (V ⊓ headSpace E n (i.val+1)) - dim (V ⊓ headSpace E n i.val) := by
  let f : (Fin n → E) →ₗ[E] E := LinearMap.proj i
  let W := V ⊓ headSpace E n (i.val+1)
  let H := V ⊓ headSpace E n i.val
  have he : W ⊓ LinearMap.ker f = H := by
    apply le_antisymm
    · rintro x ⟨⟨hx,h⟩,hz⟩
      refine ⟨hx,fun j hj => ?_⟩
      rcases hj.eq_or_lt with a|a
      · have : j = i := Fin.ext a.symm
        subst j
        exact hz
      exact h j (Nat.succ_le_of_lt a)
    rintro x ⟨hx,h⟩
    exact ⟨⟨hx,fun j hj => h j (by omega)⟩,h i (by omega)⟩
  have hr := (f.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq W,map_comap_subtype,he] at hr
  change _ = (finrank E W:ℝ) - finrank E H
  rw [← hr,Nat.cast_add,add_sub_cancel_right]
  by_cases h : pivot V i
  · obtain ⟨x,hx,h1,hz⟩ := h
    have hu : W.map f = ⊤ := by
      apply top_unique
      intro y _
      refine ⟨y • x,Submodule.smul_mem _ _ ⟨hx,fun j hj => hz j hj⟩,?_⟩
      change y * x i = y
      rw [h1,mul_one]
    rw [hu,finrank_top,Module.finrank_self,Nat.cast_one]
    exact ite_eq_left ⟨x,hx,h1,hz⟩
  have hu : W.map f = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
    change x i = 0
    by_contra hn
    exact h ⟨(x i)⁻¹ • x,V.smul_mem _ hx,inv_mul_cancel₀ hn,fun j hj => by
      change (x i)⁻¹*x j = 0
      rw [show x j = 0 from hz j hj,mul_zero]⟩
  rw [hu,finrank_bot,Nat.cast_zero,ite_eq_right h]


theorem pivot_iff (i : Fin n) :
    pivot V i ↔ (Pi.single i (1:E) : Fin n → E) ∈ V ⊔ headSpace E n i.val := by
  constructor
  · rintro ⟨x,hx,h1,hz⟩
    refine Submodule.mem_sup.mpr ⟨x,hx,Pi.single i (1:E) - x,?_,by abel⟩
    intro j hj
    change (Pi.single i (1:E) : Fin n → E) j - x j = 0
    rcases hj.eq_or_lt with he|he
    · rw [← Fin.ext he,Pi.single_eq_same,h1,sub_self]
    rw [Pi.single_eq_of_ne (by intro h; subst j; omega),hz j (by omega),sub_self]
  intro h
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
  have hs (j : Fin n) (hj : i.val ≤ j.val) : x j = (Pi.single i (1:E) : Fin n → E) j := by
    rw [← hxy, Pi.add_apply, show y j = 0 from hy j hj,add_zero]
  exact ⟨x,hx,(hs i le_rfl).trans (Pi.single_eq_same ..),fun j hj =>
    (hs j (by omega)).trans (Pi.single_eq_of_ne (by intro h; subst j; omega) _)⟩

theorem pivot_sum (d : ℕ → ℝ) :
    (∑ i : Fin n, (d (birth V i) - d (i.val+1))) =
      ∑ j : Fin n, if pivot V j then d 0-d (j.val+1) else 0 := by
  rw [gain_sum,← Fin.sum_univ_eq_sum_range (fun j => (d 0-d (j+1)) *
    (dim (V ⊓ headSpace E n (j+1)) - dim (V ⊓ headSpace E n j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← head_step V j]
  split <;> simp_all

variable (W : ℕ → Submodule E (Fin n → E)) (N : ℕ) (i : Fin n)

def peak := ((range N).filter (fun j => pivot (W (j+1)) i)).card

theorem peak_iff (h : Antitone W) (j : ℕ) :
    j < peak W N i ↔ j < N ∧ pivot (W (j+1)) i := by
  let S := (range N).filter (fun j => pivot (W (j+1)) i)
  have hd (k l : ℕ) (hk : k ∈ S) (hl : l ≤ k) : l ∈ S := by
    obtain ⟨hk',x,hx,hi,hj⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hl (mem_range.mp hk')),
      x,h (Nat.succ_le_succ hl) hx,hi,hj⟩
  suffices j < S.card ↔ j ∈ S from by simpa [S,peak] using this
  constructor
  · intro hj
    by_contra hn
    have ht : S ⊆ range j := fun k hk =>
      mem_range.mpr (lt_of_not_ge fun h' => hn (hd k _ hk h'))
    exact (not_le.mpr hj) ((card_le_card ht).trans_eq (card_range j))
  intro hj
  have ht : Finset.range (j+1) ⊆ S := fun k hk =>
    hd _ _ hj (Nat.le_of_lt_succ (mem_range.mp hk))
  exact (card_range (j+1)).symm.trans_le (card_le_card ht)

theorem peak_sum :
    (∑ j ∈ range N, (dim (W (j+1) ⊓ headSpace E n (i.val+1)) -
      dim (W (j+1) ⊓ headSpace E n i.val))) = peak W N i := by
  simp_rw [← head_step _ i]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

end
end Erdos137.Scalar.Frame.Polar
