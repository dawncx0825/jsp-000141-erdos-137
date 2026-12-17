import ScalarFlag
import ScalarExchange

/- One round of the equal-envelope construction in S §9.6. We can use a
full auxiliary copy, including a line for an index that stays unchanged.
The exchange maps do not depend on the slot or the level. -/
namespace Erdos137.Scalar
open Module Submodule Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

theorem row_mono (A : Matrix (Fin 2) (Fin 2) K) {q p : Fin (n+1) → ℕ}
    (h : ∀ i, q i ≤ p i) (m : ℕ) : rowLevel A q m ≤ rowLevel A p m := by
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨⟨i.val,i.property.trans (h _)⟩,rfl⟩

theorem row_top (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0)
    (q : Fin (n+1) → ℕ) (m : ℕ) (hm : ∀ i, m ≤ q i) : rowLevel A q m = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [row_dimension A hA,finrank_top]
  simp [hm]

theorem row_bot (A : Matrix (Fin 2) (Fin 2) K)
    (q : Fin (n+1) → ℕ) (m : ℕ) (hm : ∀ i, q i < m) : rowLevel A q m = ⊥ := by
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨i,_⟩
  exact ((hm i.val).not_ge i.property).elim

theorem clipped_lower (N t a h k : ℕ) (i : Fin (2*N+1)) :
    2*N*t-a*h ≤ clipped N t a h k i := by
  exact tsub_le_tsub (Nat.le_add_right ..) (Nat.mul_le_mul_left _ (min_le_right ..))

theorem clipped_upper (N t a h k : ℕ) (i : Fin (2*N+1)) :
    clipped N t a h k i ≤ 2*N*t+a*k := by
  exact (Nat.sub_le ..).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right ..)) _)

theorem clipped_raise (N t a h k : ℕ) (hh : h ≤ k) (i : Fin (2*N+1)) :
    clipped N t a h h i ≤ clipped N t a h k i := by
  exact tsub_le_tsub (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (min_le_min le_rfl hh)) _) le_rfl

theorem clipped_lowering (N t a h k : ℕ) (hh : h ≤ k) (i : Fin (2*N+1)) :
    clipped N t a k k i ≤ clipped N t a h k i := by
  exact tsub_le_tsub le_rfl (Nat.mul_le_mul_left _ (min_le_min le_rfl hh))

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The same graph works even if the floors at other slots support
completely different flags. -/
theorem class_change (L M : Submodule K V) (hle : L ≤ M) :
    (L.prod M).comap (attach LinearMap.id) = L ∧
      (L.prod M).map (merge LinearMap.id) = M := by
  rw [(exchange_levels LinearMap.id L M).1,(exchange_levels LinearMap.id L M).2]
  simp [hle]

theorem change_outside (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0)
    (N t a h k m : ℕ) :
    let L := rowLevel A (clipped N t a h k) m
    let Wlo : Submodule K (Fin (2*N+1) → K) := if m ≤ 2*N*t-a*h then ⊤ else ⊥
    let Whi : Submodule K (Fin (2*N+1) → K) := if m ≤ 2*N*t+a*k then ⊤ else ⊥
    ((L.prod Wlo).comap (attach LinearMap.id) = Wlo ∧
      (L.prod Wlo).map (merge LinearMap.id) = L) ∧
    ((Whi.prod L).comap (attach LinearMap.id) = L ∧
      (Whi.prod L).map (merge LinearMap.id) = Whi) := by
  intro L Wlo Whi
  constructor
  · apply exchange_outside
    by_cases hm : m ≤ 2*N*t-a*h
    · exact .inl (row_top A hA _ _ (fun i => hm.trans (clipped_lower N t a h k i)))
    · exact .inr (ite_eq_right hm)
  · apply exchange_outside
    by_cases hm : m ≤ 2*N*t+a*k
    · exact .inl (ite_eq_left hm)
    · exact .inr (row_bot A _ _ (fun i => (clipped_upper N t a h k i).trans_lt (not_le.mp hm)))

theorem change_inside (A : Matrix (Fin 2) (Fin 2) K)
    (N t a h k m : ℕ) (hh : h ≤ k) :
    let L := rowLevel A (clipped N t a h h) m
    let M := rowLevel A (clipped N t a h k) m
    let P := rowLevel A (clipped N t a k k) m
    ((L.prod M).comap (attach LinearMap.id) = L ∧
      (L.prod M).map (merge LinearMap.id) = M) ∧
    ((P.prod M).comap (attach LinearMap.id) = P ∧
      (P.prod M).map (merge LinearMap.id) = M) :=
  ⟨class_change _ _ (row_mono A (clipped_raise N t a h k hh) m),
   class_change _ _ (row_mono A (clipped_lowering N t a h k hh) m)⟩

end
end Erdos137.Scalar
