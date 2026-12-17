import ScalarPowered
import ScalarInterlace

/- The same common-flag construction, retaining the ambient maps.
The norm limit 2^(2r * number of classes) is independent of width w. -/
namespace Erdos137.Scalar
open Module Submodule
noncomputable section

namespace Chain
variable {K V S J : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [DecidableEq J] {A : Chain K V S}
  {Z : S → Submodule K V} {G : (S → Submodule K V) → Prop}

theorem Powered.batch (h : A.Powered Z G) (up : Bool) (tag : S → J) (L O : S → Submodule K V)
    (xs : List J) (hn : xs.Nodup) (hl : directed up A.output L)
    (ho : directed up O A.output)
    (hi : ∀ j, G (fun s => if tag s = j then L s else O s))
    (hg : ∀ j, G (fun s => if tag s = j then A.output s else O s)) :
    ((Erdos137.Scalar.batch up tag L O xs).foldl Chain.step A).Powered Z G := by
  induction xs using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs j ih =>
    have hn0 := List.nodup_append.mp hn
    have hn' : xs.Nodup ∧ j ∉ xs := ⟨hn0.1,fun h => hn0.2.2 j h j (by simp) rfl⟩
    have hp := ih hn'.1
    rw [Erdos137.Scalar.batch,List.map_append,List.foldl_append]
    refine hp.step (up,fun s => if tag s = j then L s else O s) ?_ (hi j)
    rw [batch_residue up tag L O xs hl ho j hn'.2]
    exact hg j

end Chain
namespace Setting
variable {K S J : Type} [Field K] [DecidableEq J] [Fintype J] (B : Setting K S J)

theorem norm_phase (N h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (hc : A.Powered (B.levels N 0 0) (B.Split N)) : ((B.phase N h k).foldl Chain.step A).Powered (B.levels N 0 0) (B.Split N) := by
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
      exact B.split_level N h k hk (fun s => 2*N*B.t s-B.a s*h)
        (fun s => (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) j) (by
      intro j
      rw [hA]
      exact B.split_level N h h (hh.trans hk) (fun s => 2*N*B.t s-B.a s*h)
        (fun s => (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) j)
  rw [phase,List.foldl_append]
  refine hp.batch false _ _ _ _ (Finset.nodup_toList _) ?_ ?_ ?_ ?_
  · rw [hi]; exact hdec
  · rw [hi]; exact B.le_ceil _ _ _
  · intro j
    exact B.split_level N k k hk (fun s => 2*N*B.t s+B.a s*k)
      (fun s => (Nat.add_le_add_left (Nat.mul_le_mul (B.cap s) hk) _).trans
        (by apply le_of_eq; ring)) j
  · intro j
    rw [hi]
    exact B.split_level N h k hk (fun s => 2*N*B.t s+B.a s*k)
      (fun s => (Nat.add_le_add_left (Nat.mul_le_mul (B.cap s) hk) _).trans
        (by apply le_of_eq; ring)) j

theorem norm_schedule (N w r : ℕ) (h : r*w ≤ N) :
    ((B.schedule N w r).foldl Chain.step
      (Chain.start (B.levels N 0 0))).Powered (B.levels N 0 0) (B.Split N) := by
  induction r with
  | zero => exact Chain.powered_start _ _
  | succ r ih =>
    rw [schedule,List.foldl_append]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact B.norm_phase N _ _ hi h _ (B.schedule_output N w r) (ih (hi.trans h))


theorem normed (r w : ℕ) :
    let N := r*w
    let C := B.complete r w
    ∃ (us vs : List (C.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Route C.input ⊤ ⊥ us (B.levels N 0 0 :: ts) ∧
      Route C.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, B.Split N T) ∧ (∀ T ∈ xs ++ ys, B.Split N T) ∧
      xs.length + ys.length = r*(2*Fintype.card J) ∧
      ∀ (e : Energy (Space K N)) (x : C.U),
        Chain.work e vs x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N C
  have h : (B.complete r w).Powered (B.levels (r*w) 0 0) (B.Split (r*w)) := B.norm_schedule _ w r le_rfl
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hd,ht,hg,hn⟩ := h
  have hp := hd.route
  rw [B.complete_output] at hp
  have hh := hp.path.length
  rw [List.length_append,List.length_cons,finrank_bot,add_zero,finrank_top,
    B.complete_degree] at hh
  have hd' : finrank K (Space K (r*w)) = 2*(r*w)+1 := by simp [Space]
  rw [hd'] at hh
  have he := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hh
  have hlen : xs.length + ys.length = r*(2*Fintype.card J) := by omega
  rw [hlen] at hn
  exact ⟨us,fs ++ (B.complete r w).read :: gs,ts,xs,ys,hi,hp,ht,hg,hlen,hn⟩


end Setting
end
end Erdos137.Scalar
