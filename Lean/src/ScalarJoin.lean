import ScalarComponent

/- Assemble a finite family of independent components directly on the
product of their original domains. The total map and the common
domain of the subquotient do not depend on the slot or the level. -/
namespace Erdos137.Scalar.Component
open Module Submodule LinearMap
noncomputable section
variable {K S V M : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype M] [Nonempty M] (A : M → Chain K V S)

def readAll : (∀ m, (A m).U) →ₗ[K] (M → V) :=
  LinearMap.pi (fun m => (A m).read.comp (LinearMap.proj m))

def combined : Chain K V S where
  U := ∀ m, (A m).U
  P := Submodule.pi Set.univ (fun m => (A m).P)
  read := total.comp (readAll A)
  onto v := by
    classical
    let j : M := Classical.arbitrary M
    choose x hx hv using fun m => (A m).onto (if m=j then v else 0)
    refine ⟨x,fun m _ => hx m,?_⟩
    change total (K := K) (fun m => (A m).read (x m)) = _
    rw [total_apply]
    simp [hv]
  input s := Submodule.pi Set.univ (fun m => (A m).input s)

omit [Fintype M] [Nonempty M] in
theorem level_image (s : S) :
    ((Submodule.pi Set.univ (fun m => (A m).P)) ⊓
      (Submodule.pi Set.univ (fun m => (A m).input s))).map (readAll A) =
    Submodule.pi Set.univ (fun m => (A m).output s) := by
  ext y
  constructor
  · rintro ⟨x,⟨hp,hx⟩,rfl⟩ m _
    exact ⟨x m,⟨hp m (Set.mem_univ _),hx m (Set.mem_univ _)⟩,rfl⟩
  · intro hy
    have h (m : M) : ∃ x ∈ (A m).P ⊓ (A m).input s, (A m).read x = y m :=
      hy m (Set.mem_univ _)
    choose x hx he using h
    exact ⟨x,⟨fun m _ => (hx m).1,fun m _ => (hx m).2⟩,funext he⟩

theorem output (s : S) : (combined A).output s =
    (Submodule.pi Set.univ (fun m => (A m).output s)).map total := by
  rw [← level_image A s,← Submodule.map_comp]
  rfl

theorem single (s : S) (m : M) (h : ∀ i, i ≠ m → (A i).output s = ⊥) :
    (combined A).output s = (A m).output s ∧
    (Submodule.pi Set.univ (fun i => (A i).output s)) ⊓
      ker (total (K := K) (V := V) (M := M)) = ⊥ := by
  classical
  rw [output]
  exact quotient _ m h

theorem top (s : S) (h : ∀ i, (A i).output s = ⊤) : (combined A).output s = ⊤ := by
  classical
  let m : M := Classical.arbitrary M
  rw [output]
  apply top_unique
  intro x _
  let y : M → V := fun i => if i=m then x else 0
  refine ⟨y,?_,?_⟩
  · intro i _
    change y i ∈ (A i).output s
    rw [h]
    exact Submodule.mem_top
  · rw [total_apply]
    simp [y]

theorem dimension :
    finrank K (combined A).U = ∑ m, finrank K (A m).U := by
  change finrank K (∀ m, (A m).U) = _
  exact Module.finrank_pi_fintype K

end
end Erdos137.Scalar.Component
