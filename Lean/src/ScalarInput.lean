import ScalarCommon
import ScalarAll

/- The primitive blocks entering the exchanges are all scalar sums,
and hence define actual nested input levels. -/
namespace Erdos137.Scalar
open Module Submodule Matrix
noncomputable section

theorem Chain.input_mono {K V S : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Chain K V S)
    (xs : List (Bool × (S → Submodule K V))) (s z : S)
    (ha : A.input s ≤ A.input z) (hx : ∀ x ∈ xs, x.2 s ≤ x.2 z) :
    (xs.foldl Chain.step A).input s ≤ (xs.foldl Chain.step A).input z := by
  induction xs generalizing A with
  | nil => exact ha
  | cons u xs ih =>
    refine ih _ ?_ (fun x h => hx x (by simp [h]))
    have hu := hx u (by simp)
    rcases u with ⟨b,M⟩
    cases b <;> exact fun _ h => ⟨ha h.1,hu h.2⟩

namespace Setting
variable {K S J : Type} [Field K] {B : Setting K S J}

theorem Split.antitone {N : ℕ} {L : S × ℕ → Submodule K (Space K N)}
    (h : B.Split N L) (s : S) : Antitone (fun m => L (s,m)) := by
  obtain ⟨j,q,_,h⟩ := h
  have he : (fun m => L (s,m)) = rowLevel (B.A j) (q s) :=
    funext fun m => (h s m).1.symm
  rw [he]
  exact row_antitone _ _

variable (B) [DecidableEq J] [Fintype J]

theorem split_phase (N h k : ℕ) (hk : k ≤ N) :
    ∀ x ∈ B.phase N h k, B.Split N x.2 := by
  intro x hx
  simp only [phase,batch,List.mem_append,List.mem_map] at hx
  rcases hx with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
  · exact B.split_level N h k hk (fun s => 2*N*B.t s-B.a s*h)
      (fun s => (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) j
  · exact B.split_level N k k hk (fun s => 2*N*B.t s+B.a s*k)
      (fun s => (Nat.add_le_add_left (Nat.mul_le_mul (B.cap s) hk) _).trans
        (by apply le_of_eq; ring)) j

theorem split_schedule (N w r : ℕ) (h : r*w ≤ N) :
    ∀ x ∈ B.schedule N w r, B.Split N x.2 := by
  induction r with
  | zero => simp [schedule]
  | succ r ih =>
    intro x hx
    rw [schedule,List.mem_append] at hx
    exact hx.elim (ih ((Nat.mul_le_mul_right w (Nat.le_succ r)).trans h) x)
      (B.split_phase _ _ _ h x)

theorem input_antitone (r w : ℕ) (s : S) :
    Antitone (fun m => (B.complete r w).input (s,m)) := by
  intro m l h
  unfold complete
  apply Chain.input_mono
  · exact row_antitone _ _ h
  · exact fun x hx => (B.split_schedule _ w r le_rfl x hx).antitone s h

end Setting
end
end Erdos137.Scalar
