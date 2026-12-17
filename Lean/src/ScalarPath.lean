import ScalarChain

/- A single common flag, recorded from the top down by its successive
linear maps. Each leaf is an actual subquotient identified with V. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

inductive Path (L : S → Submodule K U) :
    Submodule K U → Submodule K U → List (S → Submodule K V) → Prop where
  | nil (A) : Path L A A []
  | cons {A B C : Submodule K U} {X : S → Submodule K V}
      {xs : List (S → Submodule K V)} (f : U →ₗ[K] V)
      (h : ∀ v, ∃ x ∈ A, f x = v)
      (hB : A ⊓ ker f = B)
      (hX : ∀ s, (A ⊓ L s).map f = X s)
      (tail : Path L B C xs) : Path L A C (X :: xs)

namespace Path
variable {L : S → Submodule K U} {A B C : Submodule K U}
  {xs ys : List (S → Submodule K V)}

theorem append (p : Path L A B xs) (q : Path L B C ys) :
    Path L A C (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons f h hB hX _ ih => exact .cons f h hB hX (ih q)

theorem prod (p : Path L A B xs) (M : S → Submodule K V) (D : Submodule K V) :
    Path (fun s => (L s).prod (M s)) (A.prod D) (B.prod D) xs := by
  induction p with
  | nil => exact .nil _
  | @cons A B C X xs f h hB hX _ ih =>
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

theorem length [FiniteDimensional K V] [FiniteDimensional K U] (p : Path L A B xs) :
    xs.length * finrank K V + finrank K B = finrank K A := by
  induction p with
  | nil => simp
  | @cons A B C X xs f h hB hX _ ih =>
    have hs : Function.Surjective (f.comp A.subtype) := by
      intro v
      obtain ⟨x,hx,hv⟩ := h v
      exact ⟨⟨x,hx⟩,hv⟩
    have he := (f.comp A.subtype).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hs,finrank_top,LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq A,map_comap_subtype,hB] at he
    rw [List.length_cons,Nat.add_mul,one_mul]
    omega
end Path

namespace Chain
variable [FiniteDimensional K V]

def Done (A : Chain K V S) (xs ys : List (S → Submodule K V)) : Prop :=
  Path A.input ⊤ A.P xs ∧ Path A.input (A.P ⊓ ker A.read) ⊥ ys

omit [FiniteDimensional K V] in
theorem Done.path {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    (h : A.Done xs ys) : Path A.input ⊤ ⊥ (xs ++ A.output :: ys) :=
  h.1.append (.cons A.read A.onto rfl (fun _ => rfl) h.2)

theorem done_start (L : S → Submodule K V) : (start L).Done [] [] := by
  refine ⟨.nil _,?_⟩
  change Path L (⊤ ⊓ ker LinearMap.id) ⊥ []
  rw [LinearMap.ker_id,top_inf_eq]
  exact .nil _

def residue (L : S → Submodule K V) (u : Bool × (S → Submodule K V)) :
    S → Submodule K V := fun s => if u.1 then L s ⊓ u.2 s else L s ⊔ u.2 s

theorem Done.raise {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    (h : A.Done xs ys) (M : S → Submodule K V) :
    (A.raise M).Done xs (residue A.output (true,M) :: ys) := by
  have hl := h.1.prod M ⊤
  have hr := h.2.prod M ⊥
  rw [Submodule.prod_top] at hl
  rw [Submodule.prod_bot] at hr
  refine ⟨hl,.cons (snd K A.U V) ?_ ?_ ?_ hr⟩
  · intro v
    obtain ⟨x,hx,hv⟩ := A.onto (-v)
    exact ⟨(x,v),⟨⟨hx,Submodule.mem_top⟩,show A.read x + v = 0 by rw [hv,neg_add_cancel]⟩,rfl⟩
  · ext ⟨x,y⟩
    change ((x ∈ A.P ∧ y ∈ (⊤ : Submodule K V)) ∧ A.read x + y = 0) ∧ y = 0 ↔
      (x ∈ A.P ∧ A.read x = 0) ∧ y ∈ (⊥ : Submodule K V)
    by_cases hy : y = 0 <;> simp [hy]
  · intro s
    rw [inf_right_comm]
    have he : A.P.prod ⊤ ⊓ (A.input s).prod (M s) = (A.P ⊓ A.input s).prod (M s) := by
      ext ⟨x,y⟩
      simp [and_assoc]
    change ((A.P.prod ⊤ ⊓ (A.input s).prod (M s)) ⊓ ker _).map _ = _
    rw [he]
    exact A.displaced_raise M s

theorem Done.lower {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    (h : A.Done xs ys) (M : S → Submodule K V) :
    (A.lower M).Done (xs ++ [residue A.output (false,M)]) ys := by
  have hl := h.1.prod M ⊤
  have hr := h.2.prod M ⊥
  rw [Submodule.prod_top] at hl
  rw [Submodule.prod_bot] at hr
  refine ⟨hl.append (.cons (A.read.coprod (-LinearMap.id)) ?_ rfl ?_ (.nil _)),?_⟩
  · intro v
    exact ⟨(0,-v),⟨A.P.zero_mem,Submodule.mem_top⟩,by simp⟩
  · intro s
    have he : A.P.prod ⊤ ⊓ (A.input s).prod (M s) = (A.P ⊓ A.input s).prod (M s) := by
      ext ⟨x,y⟩
      simp [and_assoc]
    rw [he]
    exact A.displaced_lower M s
  · have he : (A.lower M).P ⊓ ker (A.lower M).read = (A.P ⊓ ker A.read).prod ⊥ := by
      ext ⟨x,y⟩
      change ((x ∈ A.P ∧ y ∈ (⊤ : Submodule K V)) ∧ A.read x + -y = 0) ∧ A.read x = 0 ↔
        (x ∈ A.P ∧ A.read x = 0) ∧ y ∈ (⊥ : Submodule K V)
      by_cases hx : A.read x = 0 <;> simp [hx]
    rw [he]
    exact hr

end Chain
end
end Erdos137.Scalar
