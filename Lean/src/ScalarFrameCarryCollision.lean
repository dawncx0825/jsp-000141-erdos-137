import ScalarFrameCarryShear
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Shear
variable {A : Type} [CommRing A] {n d : ℕ} (hd : d ≤ n)


open Hashing

theorem disjoint {x y : Fin n → A} (hx : x ≠ y)
    (ht : ∀ j : Fin n, d ≤ j.val → x j = y j)
    (U : Fin d → Fin n → A) : project hd U x ≠ project hd U y := by
  intro he
  apply hx
  ext i
  by_cases hi : i.val < d
  · have h := congrFun he ⟨i.val,hi⟩
    have heq : ∀ j : Fin n, (if d ≤ j.val then U ⟨i.val,hi⟩ j * x j else 0) =
        (if d ≤ j.val then U ⟨i.val,hi⟩ j * y j else 0) := by
      intro j
      split <;> first | rfl | rw [ht j (by assumption)]
    unfold project at h
    simp_rw [heq] at h
    exact add_right_cancel h
  exact ht i (le_of_not_gt hi)

variable [Fintype A]
theorem collision {x y : Fin n → A} (hx : x ≠ y)
    (hxy : ∀ j, x j ≠ y j → IsUnit (y j-x j)) :
    𝔼 U, score (project hd U x) (project hd U y) ≤ 0 := by
  by_cases h : ∀ j : Fin n, d ≤ j.val → x j = y j
  · simp [score,disjoint hd hx h]
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  exact (Hashing.uniform (fun U => project hd U x) (fun U => project hd U y)
    (translate hd hj (hxy j hne))).le

theorem choose {X : Type} [Nonempty X] [Fintype X]
    (f : X → Fin n → A) (hf : Function.Injective f)
    (hxy : ∀ x y j, f x j ≠ f y j → IsUnit (f y j - f x j)) :
    ∃ U, 𝔼 z, Hashing.skip (fun x => project hd U (f x)) z ≤
      (Fintype.card (Fin d → A) : ℝ)/Fintype.card X :=
  Hashing.select (fun U x => project hd U (f x))
    (fun x y h => collision hd (hf.ne h) (hxy x y))

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
