import UpBands
namespace Erdos137.Price
open OAI.NumberTheory.Beal Erdos137.Up Finset MeasureTheory
open scoped Classical
noncomputable section

def onBand (D : Band) (g : ℝ → ℝ) :=
  ∫ t in 1/D.hi..1/D.lo, g t

theorem mean_tag (D : Band) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (1/D.hi) (1/D.lo))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (1/D.hi) (1/D.lo), onBand D g ≤ D.width * (g t + ε) := by
  have hl := one_div_lt_one_div_of_lt D.pos D.lt
  let c := onBand D g / D.width - ε
  by_contra! h
  have hc : ∀ t ∈ Set.Ioo (1/D.hi) (1/D.lo), g t ≤ c := fun t ht =>
    le_sub_iff_add_le.mpr ((lt_div_iff₀' D.width_pos).mpr (h t ht)).le
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hl.le hg
    (intervalIntegrable_const (c:=c)) hc
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  change onBand D g ≤ D.width * c at hi
  unfold c at hi
  rw [mul_sub,mul_div_cancel₀ _ D.width_pos.ne'] at hi
  exact (sub_lt_self _ (mul_pos D.width_pos hε)).not_ge hi

variable {p : ℝ} (m : Mesh p)
theorem width_mesh : ∑ x : ↥m.s, (m.band x).width = 1 - 1/p := by
  have h := m.telescope (fun z => 1/z) 1 m.start
  rw [Finset.sum_subtype (p:=(· ∈ m.s)) m.s (fun _ => Iff.rfl),div_one] at h
  exact (sum_congr rfl fun i _ => (ite_eq_left (m.ge _ i.property)).symm).trans h.symm

theorem inv_mesh {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (1/p) 1) :
    ∑ x : ↥m.s, onBand (m.band x) g = ∫ t in 1/p..1, g t := by
  have h := m.telescope (fun z => ∫ t in 1/p..1/z, g t) 1 m.start
  rw [Finset.sum_subtype (p:=(· ∈ m.s)) m.s (fun _ => Iff.rfl),div_one,
    intervalIntegral.integral_same,sub_zero] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (m.ge _ i.property)]
  have hx := m.ge _ i.property
  have hz := m.top _ i.property
  have h₁ := one_div_le_one_div_of_le (m.band i).hi_pos hz
  have h₂ := (one_div_lt_one_div_of_lt (m.band i).pos (m.band i).lt).le
  have h₃ : 1 / (m.band i).lo ≤ 1 := (div_le_self one_pos.le hx)
  have h₄ := h₁.trans (h₂.trans h₃)
  have hr := hg.mono_set (show Set.uIcc (1/p) (1/(m.band i).hi) ⊆ Set.uIcc (1/p) 1 by
    rw [Set.uIcc_of_le h₁,Set.uIcc_of_le h₄];exact Set.Icc_subset_Icc le_rfl (h₂.trans h₃))
  have hl := hg.mono_set (show Set.uIcc (1/(m.band i).hi) (1/(m.band i).lo) ⊆ Set.uIcc (1/p) 1 by
    rw [Set.uIcc_of_le h₂,Set.uIcc_of_le h₄];exact Set.Icc_subset_Icc h₁ h₃)
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans
    (intervalIntegral.integral_add_adjacent_intervals hr hl))

end
end Erdos137.Price
#print axioms Erdos137.Price.mean_tag
#print axioms Erdos137.Price.inv_mesh

namespace Erdos137.Price
open OAI.NumberTheory.Beal Erdos137.Up Finset MeasureTheory
open scoped Classical
noncomputable section

theorem mesh_small {p h : ℝ} (hp : 1 < p) (hh : 0 < h) (S : Finset ℝ) :
    ∃ m : Mesh p, (∀ x ∈ S, 1 ≤ x → x < p → x ∈ m.s) ∧
      ∀ x : ↥m.s, (m.band x).hi ≤ (m.band x).lo + h := by
  let N := ⌊p/h⌋₊ + 1
  let s := insert 1 ((S ∪ (range N).image (fun i : ℕ => (i:ℝ)*h)).filter (fun x => 1 ≤ x ∧ x < p))
  obtain ⟨m,hm⟩ := mesh_exists s (mem_insert_self ..) fun x hx => by
    rcases mem_insert.mp hx with rfl|e
    · exact ⟨le_rfl,hp⟩
    exact (mem_filter.mp e).2
  refine ⟨m,fun x hx h₀ h₁ => ?_,fun x => ?_⟩
  · rw [hm];exact mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hx,h₀,h₁⟩)
  let i := ⌊x.val/h⌋₊ + 1
  have hx : x.val < i*h := by
    rw [← div_lt_iff₀ hh]
    exact_mod_cast Nat.lt_floor_add_one (x.val/h)
  have hx' : (i:ℝ)*h ≤ x.val+h := by
    have hf := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (show 0 ≤ x.val from (m.band x).pos.le) hh.le))
    unfold i;push_cast;linarith
  by_cases h₁ : (i:ℝ)*h < p
  · have hi : i ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((le_div_iff₀ hh).mpr h₁.le)))
    have he : (i:ℝ)*h ∈ m.s := by
      rw [hm];exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩),(m.ge _ x.property).trans hx.le,h₁⟩)
    exact (m.apart _ x.property _ he hx).trans hx'
  exact (m.top _ x.property).trans ((le_of_not_gt h₁).trans hx')
end
end Erdos137.Price
#print axioms Erdos137.Price.mesh_small
