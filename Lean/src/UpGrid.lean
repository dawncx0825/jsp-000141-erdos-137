import ShiftBilin

namespace Erdos137.Up
open Erdos137.Shift Finset
open scoped Classical
noncomputable section

theorem chain_grid (s : Finset ℝ) (b : ℝ) (h : ∀ x ∈ s, x < b) :
    ∃ y : ℝ → ℝ, ∀ f : ℝ → ℝ, ∀ r ∈ s, f r - f b =
      ∑ x ∈ s, if r ≤ x then f x - f (y x) else 0 := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => exact ⟨id,by simp⟩
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    obtain ⟨y,hy⟩ := ih a ha
    refine ⟨fun x => if x = a then b else y x, fun f r hr => ?_⟩
    simp only [sum_insert hn,ite_true]
    have he :
        (∑ x ∈ s, if r ≤ x then f x - f (if x=a then b else y x) else 0) =
          ∑ x ∈ s, if r ≤ x then f x - f (y x) else 0 :=
      sum_congr rfl fun x hx => by rw [ite_eq_right (ha x hx).ne]
    rw [he]
    rcases mem_insert.mp hr with rfl|hr'
    · rw [ite_eq_left le_rfl,sum_eq_zero (fun x hx => ite_eq_right (ha x hx).not_ge),add_zero]
    rw [ite_eq_left (ha r hr').le,← hy f r hr']
    ring

def knots (a b : ℝ) (J : JumpTest) :=
  (((J.trunc b).image (fun i => max a (J.pos i))).filter (· < b))

theorem knots_bounds (a b : ℝ) (J : JumpTest) {x : ℝ} (hx : x ∈ knots a b J) :
    a ≤ x ∧ x < b := by
  obtain ⟨h,hb⟩ := mem_filter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨le_max_left _ _,hb⟩

theorem ends_grid {a b : ℝ} (hab : a ≤ b) (s : Finset ℝ) (h : ∀ x ∈ s, a ≤ x ∧ x < b) :
    ∃ y : ℝ → ℝ, ∀ J : JumpTest, knots a b J ⊆ s → ∀ f : ℝ → ℝ,
      J.ends a b f = ∑ x ∈ s, J.eval x * (f x⁻¹ - f (y x)⁻¹) := by
  obtain ⟨y,hy⟩ := chain_grid s b (fun x hx => (h x hx).2)
  refine ⟨y,fun J hs f => ?_⟩
  have he (x : ℝ) (hx : x ∈ s) : J.eval x = ∑ i ∈ J.trunc b,
      if max a (J.pos i) ≤ x then J.coeff i else 0 := by
    rw [J.eval_eq (h x hx).2.le]
    simp only [max_le_iff,(h x hx).1,true_and]
  rw [JumpTest.ends]
  have hh := (show ∀ x ∈ s, J.eval x * (f x⁻¹ - f (y x)⁻¹) =
      ∑ i ∈ J.trunc b, (if max a (J.pos i) ≤ x then J.coeff i else 0) * (f x⁻¹ - f (y x)⁻¹)
        from fun x hx => by rw [he x hx,sum_mul])
  rw [sum_congr rfl hh]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun i hi => ?_
  rcases (max_le hab (J.mem_trunc.mp hi)).eq_or_lt with he|hl
  · rw [he,sub_self,mul_zero]
    exact (sum_eq_zero fun x hx => by rw [ite_eq_right (h x hx).2.not_ge,zero_mul]).symm
  have hm := hs (mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,hl⟩)
  have hr := hy (fun x => f x⁻¹) _ hm
  rw [hr,mul_sum]
  exact sum_congr rfl fun x _ => by split <;> simp

end
end Erdos137.Up
#print axioms Erdos137.Up.ends_grid
