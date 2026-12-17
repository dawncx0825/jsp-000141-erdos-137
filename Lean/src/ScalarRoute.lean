import ScalarPath

/- Record also the actual linear map on the entire input, not merely
the subquotient. The extension off the smaller subspace matters for
the operator norm, although it does not change the induced flag. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

inductive Route (L : S → Submodule K U) :
    Submodule K U → Submodule K U → List (U →ₗ[K] V) → List (S → Submodule K V) → Prop where
  | nil (A) : Route L A A [] []
  | cons {A B C : Submodule K U} {X : S → Submodule K V}
      {xs : List (S → Submodule K V)} {fs : List (U →ₗ[K] V)} (f : U →ₗ[K] V)
      (h : ∀ v, ∃ x ∈ A, f x = v)
      (hB : A ⊓ ker f = B)
      (hX : ∀ s, (A ⊓ L s).map f = X s)
      (tail : Route L B C fs xs) : Route L A C (f :: fs) (X :: xs)

namespace Route
variable {L : S → Submodule K U} {A B C : Submodule K U}
  {xs ys : List (S → Submodule K V)} {fs gs : List (U →ₗ[K] V)}

theorem path (p : Route L A B fs xs) : Path L A B xs := by
  induction p with
  | nil => exact .nil _
  | cons f h hB hX _ ih => exact .cons f h hB hX ih

theorem append (p : Route L A B fs xs) (q : Route L B C gs ys) :
    Route L A C (fs ++ gs) (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons f h hB hX _ ih => exact .cons f h hB hX (ih q)

theorem le (p : Route L A B fs xs) : B ≤ A := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ he _ _ it =>
    rw [← he] at it
    exact it.trans inf_le_left

theorem kernel (p : Route L A B fs xs) (x : U) (hx : x ∈ A) :
    (∀ f ∈ fs, f x = 0) ↔ x ∈ B := by
  induction p with
  | nil => simp [hx]
  | @cons A B C X xs fs f h hB hX tail ih =>
    have hc := tail.le
    have hz : f x = 0 ↔ x ∈ B := by rw [← hB,mem_inf,mem_ker,and_iff_right hx]
    simp only [List.forall_mem_cons,hz]
    exact ⟨fun h => (ih h.1).mp h.2,fun h => ⟨hc h,(ih (hc h)).mpr h⟩⟩

theorem prod (p : Route L A B fs xs) (M : S → Submodule K V) (D : Submodule K V) :
    Route (fun s => (L s).prod (M s)) (A.prod D) (B.prod D)
      (fs.map (fun f => f.comp (fst K U V))) xs := by
  induction p with
  | nil => exact .nil _
  | @cons A B C X xs fs f h hB hX _ ih =>
    refine .cons (f.comp (fst K U V)) ?_ ?_ ?_ ih
    · intro v
      obtain ⟨x,hx,hv⟩ := h v
      exact ⟨(x,0),⟨hx,D.zero_mem⟩,hv⟩
    · rw [← hB]
      ext ⟨x,y⟩
      simp [and_assoc,and_comm]
    · intro s
      rw [← hX]
      ext v
      constructor
      · rintro ⟨⟨x,y⟩,⟨⟨hx,_⟩,⟨hl,_⟩⟩,rfl⟩
        exact ⟨x,⟨hx,hl⟩,rfl⟩
      · rintro ⟨x,⟨hx,hl⟩,rfl⟩
        exact ⟨(x,0),⟨⟨hx,D.zero_mem⟩,⟨hl,(M s).zero_mem⟩⟩,rfl⟩

end Route
end
end Erdos137.Scalar
