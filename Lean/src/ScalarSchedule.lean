import ScalarBatch

/- Interlacing for finitely many classes, with a common linear subquotient
for all slots and all levels. The hypotheses describe one component.
No compatibility is required between the flags of distinct classes. -/
namespace Erdos137.Scalar
open Module Matrix Submodule Finset
noncomputable section

structure Setting (K S J : Type) [Field K] where
  tag : S → J
  t : S → ℕ
  a : S → ℕ
  cap : ∀ s, a s ≤ 2*t s
  A : J → Matrix (Fin 2) (Fin 2) K
  det : ∀ j, (A j).det ≠ 0

namespace Setting
variable {K S J : Type} [Field K] (B : Setting K S J)

abbrev Space (K : Type) (N : ℕ) := Fin (2*N+1) → K

def levels (N h k : ℕ) (x : S × ℕ) : Submodule K (Space K N) :=
  rowLevel (B.A (B.tag x.1)) (clipped N (B.t x.1) (B.a x.1) h k) x.2

def floorLevel (N h : ℕ) (x : S × ℕ) : Submodule K (Space K N) :=
  if x.2 ≤ 2*N*B.t x.1-B.a x.1*h then ⊤ else ⊥

def ceilLevel (N k : ℕ) (x : S × ℕ) : Submodule K (Space K N) :=
  if x.2 ≤ 2*N*B.t x.1+B.a x.1*k then ⊤ else ⊥

theorem floor_le (N h k : ℕ) : B.floorLevel N h ≤ B.levels N h k := by
  rintro ⟨s,m⟩
  change (if m ≤ 2*N*B.t s-B.a s*h then ⊤ else ⊥) ≤ rowLevel _ _ _
  split
  · rename_i hm
    exact (row_top _ (B.det _) _ _ (fun i =>
      hm.trans (clipped_lower N (B.t s) (B.a s) h k i))).ge
  · exact bot_le

theorem le_ceil (N h k : ℕ) : B.levels N h k ≤ B.ceilLevel N k := by
  rintro ⟨s,m⟩
  change rowLevel _ _ _ ≤ (if m ≤ 2*N*B.t s+B.a s*k then ⊤ else ⊥)
  split
  · exact le_top
  · rename_i hm
    exact (row_bot _ _ _ (fun i =>
      (clipped_upper N (B.t s) (B.a s) h k i).trans_lt (not_le.mp hm))).le

theorem level_zero (N : ℕ) (x : S × ℕ) :
    B.levels N 0 0 x = if x.2 ≤ 2*N*B.t x.1 then ⊤ else ⊥ := by
  have h1 := B.floor_le N 0 0 x
  have h2 := B.le_ceil N 0 0 x
  simp only [floorLevel,ceilLevel,mul_zero,tsub_zero,add_zero] at h1 h2
  exact le_antisymm h2 h1

variable [DecidableEq J] [Fintype J]

def phase (N h k : ℕ) :=
  batch true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (B.floorLevel N h) Finset.univ.toList ++
  batch false (fun x : S × ℕ => B.tag x.1) (B.levels N k k)
    (B.ceilLevel N k) Finset.univ.toList

theorem phase_output (N h k : ℕ) (hh : h ≤ k)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h) :
    ((B.phase N h k).foldl Chain.step A).output = B.levels N k k := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (B.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact B.floor_le _ _ _)
  rw [phase,List.foldl_append]
  apply batch_complete
  · rw [hi]; exact hdec
  · rw [hi]; exact B.le_ceil _ _ _

def schedule (N w : ℕ) : ℕ → List (Bool × (S × ℕ → Submodule K (Space K N)))
  | 0 => []
  | r+1 => schedule N w r ++ B.phase N (r*w) ((r+1)*w)

theorem schedule_output (N w r : ℕ) :
    ((B.schedule N w r).foldl Chain.step (Chain.start (B.levels N 0 0))).output =
      B.levels N (r*w) (r*w) := by
  induction r with
  | zero => rw [schedule,List.foldl_nil,Chain.output_start,zero_mul]
  | succ r ih =>
    rw [schedule,List.foldl_append]
    exact B.phase_output N _ _ (Nat.mul_le_mul_right w (Nat.le_succ r)) _ ih

theorem schedule_length (N w r : ℕ) :
    (B.schedule N w r).length = r*(2*Fintype.card J) := by
  induction r with
  | zero => simp [schedule]
  | succ r ih =>
    rw [schedule,List.length_append,ih,Nat.succ_mul]
    simp [phase,batch]
    ring

/-- The actual fixed subquotient, before introducing scalar sources and sinks. -/
def complete (r w : ℕ) :=
  (B.schedule (r*w) w r).foldl Chain.step (Chain.start (B.levels (r*w) 0 0))

theorem complete_output (r w : ℕ) :
    (B.complete r w).output = B.levels (r*w) (r*w) (r*w) :=
  B.schedule_output (r*w) w r

theorem complete_degree (r w : ℕ) :
    finrank K (B.complete r w).U = (1+r*(2*Fintype.card J))*(2*(r*w)+1) := by
  unfold complete
  rw [Chain.run_dim,schedule_length,add_mul,one_mul]
  change finrank K (Space K (r*w)) + _ = _
  simp [Space]

end Setting
end
end Erdos137.Scalar
