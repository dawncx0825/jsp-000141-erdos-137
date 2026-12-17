import ScalarVolume

/- At every intermediate stage the two incoming levels are comparable.
The determinant-one-up-to-sign lifts therefore apply throughout the
actual schedule, including the off-class pieces. -/
namespace Erdos137.Scalar
open Module Submodule
noncomputable section
variable {K V S J : Type} [Field K] [AddCommGroup V] [Module K V]

def exactLevel (up : Bool) (L M : Submodule K V) : Prop :=
  ∃ f : L × M →ₗ[K] L × M, LinearMap.det f ^ 2 = 1 ∧
    let top : L × M → V := fun p =>
      if up then ((f p).1 : V) + ((f p).2 : V) else ((f p).1 : V) - ((f p).2 : V)
    let low : L × M → V := fun p => if up then ((f p).2 : V) else ((f p).1 : V)
    ((M ≤ L ∧ (∀ x y, top (x,y) = (x : V)) ∧ ∀ y, low (0,y) = (y : V)) ∨
     (L ≤ M ∧ (∀ x y, top (x,y) = (y : V)) ∧ ∀ x, low (x,0) = (x : V)))

theorem exactLevel_of_le (up : Bool) {L M : Submodule K V} (h : L ≤ M ∨ M ≤ L) :
    exactLevel up L M := by
  cases up
  · rcases h with h|h
    · obtain ⟨f,hd,hg⟩ := down_outside_volume L M h
      exact ⟨f,hd,.inr ⟨h,hg⟩⟩
    · obtain ⟨f,hd,hg⟩ := down_inside_volume L M h
      exact ⟨f,hd,.inl ⟨h,hg⟩⟩
  · rcases h with h|h
    · obtain ⟨f,hd,hg⟩ := up_inside_volume L M h
      exact ⟨f,hd,.inr ⟨h,hg⟩⟩
    · obtain ⟨f,hd,hg⟩ := up_outside_volume L M h
      exact ⟨f,hd,.inl ⟨h,hg⟩⟩

namespace Chain
variable [FiniteDimensional K V]
def Exact (A : Chain K V S) : List (Bool × (S → Submodule K V)) → Prop
  | [] => True
  | u :: xs => (∀ s, exactLevel u.1 (A.output s) (u.2 s)) ∧ (A.step u).Exact xs

theorem Exact.append {A : Chain K V S} {xs ys : List (Bool × (S → Submodule K V))}
    (h : A.Exact xs) (g : (xs.foldl Chain.step A).Exact ys) :
    A.Exact (xs ++ ys) := by
  induction xs generalizing A with
  | nil => exact g
  | cons u xs ih =>
    rw [Exact] at h
    rw [List.cons_append,Exact]
    exact ⟨h.1,ih h.2 g⟩

variable [DecidableEq J]

theorem exact_batch (up : Bool) (tag : S → J) (L O : S → Submodule K V)
    (xs : List J) (A : Chain K V S) (hl : directed up A.output L) (ho : directed up O A.output) :
    A.Exact (batch up tag L O xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact True.intro
  | append_singleton xs j ih =>
    have he : batch up tag L O (xs ++ [j]) = batch up tag L O xs ++
        [(up,fun s => if tag s = j then L s else O s)] := by simp [batch]
    rw [he]
    apply ih.append
    rw [Exact,Exact]
    refine ⟨?_,True.intro⟩
    intro s
    apply exactLevel_of_le
    rw [Chain.run,batch_eval up tag L O A.output xs hl ho]
    dsimp only
    cases up
    · have hx : L s ≤ A.output s := hl s
      have hy : A.output s ≤ O s := ho s
      split_ifs <;> first | exact .inl le_rfl | exact .inl (hx.trans hy) | exact .inr hx | exact .inl hy
    · have hx : A.output s ≤ L s := hl s
      have hy : O s ≤ A.output s := ho s
      split_ifs <;> first | exact .inl le_rfl | exact .inr (hy.trans hx) | exact .inl hx | exact .inr hy
end Chain

namespace Setting
variable [DecidableEq J] [Fintype J] (B : Setting K S J)

theorem exact_phase (N h k : ℕ) (hh : h ≤ k)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h) :
    A.Exact (B.phase N h k) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (B.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact B.floor_le _ _ _)
  rw [phase]
  refine Chain.Exact.append (Chain.exact_batch _ _ _ _ _ _ ?_ ?_) ?_
  · rw [hA]; exact hinc
  · rw [hA]; exact B.floor_le _ _ _
  · refine Chain.exact_batch _ _ _ _ _ _ ?_ ?_
    · rw [hi]; exact hdec
    · rw [hi]; exact B.le_ceil _ _ _

theorem schedule_volume (N w r : ℕ) :
    (Chain.start (B.levels N 0 0)).Exact (B.schedule N w r) := by
  induction r with
  | zero => exact True.intro
  | succ r ih =>
    rw [schedule]
    exact ih.append (B.exact_phase N _ _ (Nat.mul_le_mul_right _ (Nat.le_succ r))
      _ (B.schedule_output N w r))

end Setting
end
end Erdos137.Scalar
