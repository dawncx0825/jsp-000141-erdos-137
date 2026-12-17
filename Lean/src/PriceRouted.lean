import ScalarFrameGlobal

namespace Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Matrix
open scoped Classical
noncomputable section
variable {K α J : Type} [Field K] [Fintype α] [Fintype J] [LinearOrder J]
  (q : α → ℕ) (d : J → ℕ) (C : Matrix α J K)

omit [Fintype J] in
theorem common_leaders
    (h : ∀ b, 0 < b → Routed q d b (fun z => z ᵥ* C)) :
    ∃ x : J → α → K, (∀ j, d j = 0 → x j = 0) ∧
      (∀ j, 0 < d j → First j (x j ᵥ* C)) ∧
      ∀ b, 0 < b → Cutting q d b C (fun i => x i.val) := by
  choose! x hx he using fun j (hj : 0 < d j) => h (d j) hj j le_rfl
  let y := fun j => if 0 < d j then x j else 0
  have hy (j) (hj : 0 < d j) : y j = x j := ite_eq_left hj
  refine ⟨y,fun j hj => ite_eq_right (by omega),fun j hj => (hy j hj).symm ▸ he j hj,?_⟩
  intro b hb
  constructor
  · intro i j hj
    have hl := hb.trans_le i.property
    exact (congrFun (hy i.val hl) j).trans (hx i.val hl j (hj.trans_le i.property))
  intro i k hk
  have hl := hb.trans_le i.property
  have hh := he i.val hl
  change Signed ((y i.val ᵥ* C) k) _
  rw [hy _ hl]
  rcases hk.eq_or_lt with h|h
  · rw [ite_eq_left h,h]; exact Or.inl hh.1
  · rw [ite_eq_right h.ne];exact Or.inl (hh.2 _ h)

theorem routed_cut
    (h : ∀ b, 0 < b → Routed q d b (fun z => z ᵥ* C))
    (e : ∀ b, 0 < b → Nonempty (Live d b ≃ Live q b)) :
    ∃ (x : J → α → K) (f : ℕ → K), (∀ j, d j = 0 → x j = 0) ∧
      (∀ j, 0 < d j → First j (x j ᵥ* C)) ∧
      ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut q d b C (fun i => x i.val) ((f b)^2) := by
  obtain ⟨x,hz,hf,hc⟩ := common_leaders q d C h
  let f (b : ℕ) := if hb : 0 < b then
    (cutMatrix (Classical.choice (e b hb)) (fun i => x i.val)).det else 1
  refine ⟨x,f,hz,hf,fun b hb => ?_⟩
  unfold f
  rw [dite_eq_left hb]
  let t := Classical.choice (e b hb)
  refine ⟨?_, hc b hb, t, rfl⟩
  have hi := cut_det_mul t (hc b hb)
  exact fun hh => (left_ne_zero_of_mul_eq_one hi) (by rw [hh];simp)

end
end Erdos137.Price
#print axioms Erdos137.Price.routed_cut
