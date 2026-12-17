import ScalarPath
import ScalarBatch

/- Record the residual levels throughout a whole class batch. An old
level is sent to each auxiliary block on its own class, while every
exterior level stays at the common floor (or ceiling). -/
namespace Erdos137.Scalar
open Module Submodule
noncomputable section
variable {K V S J : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Chain
def Can (A : Chain K V S) (G : (S → Submodule K V) → Prop) : Prop :=
  ∃ xs ys, A.Done xs ys ∧ ∀ T ∈ xs ++ ys, G T

variable [FiniteDimensional K V]

theorem can_start (G : (S → Submodule K V) → Prop) (L : S → Submodule K V) :
    (start L).Can G := ⟨[],[],done_start L,by simp⟩

variable {A : Chain K V S} {G : (S → Submodule K V) → Prop}

theorem Can.step (h : A.Can G) (u : Bool × (S → Submodule K V))
    (hu : G (residue A.output u)) : (A.step u).Can G := by
  obtain ⟨xs,ys,ha,hg⟩ := h
  rcases u with ⟨b,M⟩
  cases b
  · refine ⟨_,_,ha.lower M,?_⟩
    intro T hT
    simp only [List.mem_append,List.mem_singleton] at hT
    rcases hT with (h|rfl)|h
    · exact hg T (by simp [h])
    · exact hu
    · exact hg T (by simp [h])
  · refine ⟨_,_,ha.raise M,?_⟩
    intro T hT
    simp only [List.mem_append,List.mem_cons] at hT
    rcases hT with h|rfl|h
    · exact hg T (by simp [h])
    · exact hu
    · exact hg T (by simp [h])

variable [DecidableEq J]

theorem batch_residue (up : Bool) (tag : S → J) (L O : S → Submodule K V)
    (xs : List J) (hl : directed up A.output L) (ho : directed up O A.output)
    (j : J) (hj : j ∉ xs) :
    residue ((batch up tag L O xs).foldl Chain.step A).output
      (up,fun s => if tag s = j then L s else O s) =
      fun s => if tag s = j then A.output s else O s := by
  rw [run]
  funext s
  unfold residue
  rw [batch_eval up tag L O A.output xs hl ho s]
  by_cases h : tag s = j
  · simp only [h,hj,ite_false,ite_true]
    cases up
    · exact sup_eq_left.mpr (hl s)
    · exact inf_eq_left.mpr (hl s)
  · simp only [h,ite_false]
    cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · split
      · exact sup_eq_right.mpr ((hl s).trans (ho s))
      · exact sup_eq_right.mpr (ho s)
    · split
      · exact inf_eq_right.mpr ((ho s).trans (hl s))
      · exact inf_eq_right.mpr (ho s)

theorem Can.batch (h : A.Can G) (up : Bool) (tag : S → J) (L O : S → Submodule K V)
    (xs : List J) (hn : xs.Nodup) (hl : directed up A.output L)
    (ho : directed up O A.output)
    (hg : ∀ j, G (fun s => if tag s = j then A.output s else O s)) :
    ((Erdos137.Scalar.batch up tag L O xs).foldl Chain.step A).Can G := by
  induction xs using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs j ih =>
    have hn0 := List.nodup_append.mp hn
    have hn' : xs.Nodup ∧ j ∉ xs := ⟨hn0.1,fun h => hn0.2.2 j h j (by simp) rfl⟩
    have hp := ih hn'.1
    rw [Erdos137.Scalar.batch,List.map_append,List.foldl_append]
    refine hp.step (up,fun s => if tag s = j then L s else O s) ?_
    rw [batch_residue up tag L O xs hl ho j hn'.2]
    exact hg j
end Chain
end
end Erdos137.Scalar
