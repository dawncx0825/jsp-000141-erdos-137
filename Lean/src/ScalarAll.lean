import ScalarResidue
import ScalarSchedule

/- Full common-flag statement in §9.6 for equal envelopes. The residue
at every step, even when many automorphisms share a class, is split in
one fixed basis over all slots. This is a statement on vector spaces,
before making approximations in the archimedean metrics. -/
namespace Erdos137.Scalar.Setting
open Module Submodule Matrix
noncomputable section
variable {K S J : Type} [Field K] (B : Setting K S J)

def Split (N : ℕ) (L : S × ℕ → Submodule K (Space K N)) : Prop :=
  ∃ j : J, ∃ q : S → Fin (2*N+1) → ℕ, (∀ s i, q s i ≤ 4*N*B.t s) ∧
    ∀ s, Adapted (fun m => L (s,m)) (q s) (rho (2*N) (B.A j))

variable [DecidableEq J]

theorem split_level (N h k : ℕ) (hk : k ≤ N) (f : S → ℕ)
    (hf : ∀ s, f s ≤ 4*N*B.t s) (j : J) :
    B.Split N (fun x => if B.tag x.1 = j then B.levels N h k x else
      if x.2 ≤ f x.1 then ⊤ else ⊥) := by
  let q (s : S) (i : Fin (2*N+1)) :=
    if B.tag s = j then clipped N (B.t s) (B.a s) h k i else f s
  refine ⟨j,q,?_,?_⟩
  · intro s i
    unfold q
    split
    · have ha := Nat.mul_le_mul (B.cap s) hk
      exact (clipped_upper _ _ _ _ _ _).trans
        ((Nat.add_le_add_left ha _).trans (by apply le_of_eq; ring))
    · exact hf s
  · intro s
    have he : (fun m => if B.tag s = j then B.levels N h k (s,m) else
        if m ≤ f s then ⊤ else ⊥) = rowLevel (B.A j) (q s) := by
      funext m
      by_cases hs : B.tag s = j
      · simp [hs,levels,show q s = clipped N (B.t s) (B.a s) h k from
          funext (fun _ => ite_eq_left hs)]
      · rw [ite_eq_right hs]
        split
        · rename_i hm
          exact (row_top _ (B.det j) _ _ (fun _ => by simpa [q,hs] using hm)).symm
        · rename_i hm
          exact (row_bot _ _ _ (fun _ => by simpa [q,hs] using not_le.mp hm)).symm
    rw [he]
    exact row_adapted _ (B.det _) _

variable [Fintype J]

theorem can_phase (N h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (hc : A.Can (B.Split N)) : ((B.phase N h k).foldl Chain.step A).Can (B.Split N) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (B.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact B.floor_le _ _ _)
  have hp := hc.batch true (fun x => B.tag x.1) (B.levels N h k) (B.floorLevel N h)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hA]; exact hinc)
    (by rw [hA]; exact B.floor_le _ _ _) (by
      intro j
      rw [hA]
      exact B.split_level N h h (hh.trans hk) (fun s => 2*N*B.t s-B.a s*h)
        (fun s => (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) j)
  rw [phase,List.foldl_append]
  refine hp.batch false _ _ _ _ (Finset.nodup_toList _) ?_ ?_ ?_
  · rw [hi]; exact hdec
  · rw [hi]; exact B.le_ceil _ _ _
  · intro j
    rw [hi]
    exact B.split_level N h k hk (fun s => 2*N*B.t s+B.a s*k)
      (fun s => (Nat.add_le_add_left (Nat.mul_le_mul (B.cap s) hk) _).trans
        (by apply le_of_eq; ring)) j

theorem can_schedule (N w r : ℕ) (h : r*w ≤ N) :
    ((B.schedule N w r).foldl Chain.step
      (Chain.start (B.levels N 0 0))).Can (B.Split N) := by
  induction r with
  | zero => exact Chain.can_start _ _
  | succ r ih =>
    rw [schedule,List.foldl_append]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact B.can_phase N _ _ hi h _ (B.schedule_output N w r) (ih (hi.trans h))

theorem presentation (r w : ℕ) :
    ∃ xs ys, Path (B.complete r w).input ⊤ ⊥
        (xs ++ B.levels (r*w) (r*w) (r*w) :: ys) ∧
      xs.length + ys.length = r*(2*Fintype.card J) ∧
      ∀ T ∈ xs ++ ys, B.Split (r*w) T := by
  have h : (B.complete r w).Can (B.Split (r*w)) := B.can_schedule _ w r le_rfl
  obtain ⟨xs,ys,hd,hg⟩ := h
  have hp := hd.path
  rw [B.complete_output] at hp
  refine ⟨xs,ys,hp,?_,hg⟩
  have hh := hp.length
  rw [List.length_append,List.length_cons,finrank_bot,add_zero,finrank_top,
    B.complete_degree] at hh
  have hd' : finrank K (Space K (r*w)) = 2*(r*w)+1 := by simp [Space]
  rw [hd'] at hh
  have he := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hh
  omega

omit [Fintype J] [DecidableEq J] in
theorem leading (N : ℕ) (s : S) (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (u : K) (hu : ∀ j, A 0 j = u*B.A (B.tag s) 0 j) :
    Adapted (fun m => B.levels N N N (s,m)) (clipped N (B.t s) (B.a s) N N)
      (rho (2*N) A) ∧
    ∀ i : Fin (2*N+1), (clipped N (B.t s) (B.a s) N N i : ℝ) =
      order (2*N) (B.t s) (B.a s) i.val := by
  refine ⟨?_,clipped_final _ _ _ (B.cap s)⟩
  have he : (fun m => B.levels N N N (s,m)) =
      rowLevel A (clipped N (B.t s) (B.a s) N N) :=
    funext fun m => (same_mark _ A (B.det _) ha u hu _ (clipped_monotone ..) m).symm
  rw [he]
  exact row_adapted _ ha _

end
end Erdos137.Scalar.Setting
