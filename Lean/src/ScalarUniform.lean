import ScalarEnvelope
import ScalarNested

/- The interlacing uses one scalar mechanism on an entire cluster.
Only the centre part of a copy depends on selection. All other
classes receive the common floor (up) or ceiling (down). -/
namespace Erdos137.Scalar.Sink.Envelope
open Module Submodule Setting
noncomputable section
variable {K S C J X : Type} [Field K] {P : Chart S C J X} {B : Setting K S J}
  (H : Envelope P B) (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z)

include hz in
theorem initial : Supply P N Z (B.levels N 0 0) := by
  let R : Request S C X := {
    tag := P.cell
    high := fun _ => false
    H := fun c => 2*N*H.t c
    L := fun c => 2*N*H.t c
    le := le_rfl
    cap := fun c => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))).trans (hz c)
    Z := Z
    D := P.D
    mono := P.mono
    zero := P.zero }
  refine ⟨1,by simp,fun _ => R,fun i => ⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
  intro s
  refine ⟨fun _ _ _ => le_rfl,?_⟩
  intro m
  rw [B.level_zero]
  change (if m ≤ 2*N*B.t s then ⊤ else ⊥) =
    rowLevel 1 (fun _ => 2*N*H.t (P.cell s)) m
  rw [H.ht]
  split
  · rename_i h
    exact (row_top _ (by simp) _ _ (fun _ => h)).symm
  · rename_i h
    exact (row_bot _ _ _ (fun _ => not_le.mp h)).symm

variable [DecidableEq J]

include hz in
theorem aux (up : Bool) (j : J) (h k : ℕ) (hk : k ≤ N) :
    Supply P N Z (fun x => if B.tag x.1 = j then B.levels N h k x else
      if up then H.full.floorLevel N h x else H.full.ceilLevel N k x) := by
  let F := fun c => if up then 2*N*H.t c-H.b c*h else 2*N*H.t c+H.b c*k
  let d := fun c => if H.use j then H.b c else 0
  have hd (c : C) : d c ≤ H.b c := by unfold d; split <;> simp
  let Q := fun i c => clipped N (H.t c) (d c) h k i
  have hl (i : Fin (2*N+1)) (c : C) : if up then F c ≤ Q i c else Q i c ≤ F c := by
    cases up
    · exact (clipped_upper N (H.t c) (d c) h k i).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right k (hd c)) _)
    · exact (Nat.sub_le_sub_left (Nat.mul_le_mul_right h (hd c)) _).trans
        (clipped_lower N (H.t c) (d c) h k i)
  have he (c : C) : 2*N*H.t c + H.b c*k ≤ Z :=
    (Nat.add_le_add_left (Nat.mul_le_mul (H.cap c) hk) _).trans
      ((show 2*N*H.t c+2*H.t c*N = 4*N*H.t c by ring).le.trans (hz c))
  have hf (c : C) : F c ≤ Z := by
    unfold F
    split
    · exact (Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (he c))
    · exact he c
  have hq (i : Fin (2*N+1)) (c : C) : Q i c ≤ Z :=
    (clipped_upper N (H.t c) (d c) h k i).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right k (hd c)) _).trans (he c))
  let R := fun i => P.make up j F (Q i) Z (hl i) hf (hq i)
  refine ⟨B.A j,B.det j,R,fun i =>
    ⟨rfl,rfl,fun s z hs => P.make_match up j F (Q i) Z (hl i) hf (hq i) s z hs⟩,?_⟩
  intro s q
  have ht : q = if P.tag s = j then
      clipped N (H.t (P.cell s)) (d (P.cell s)) h k else fun _ => F (P.cell s) := by
    funext i
    rw [show q i = _ from P.make_order up j F (Q i) Z (hl i) hf (hq i) s]
    split <;> rfl
  rw [ht]
  by_cases hs : P.tag s = j
  · rw [ite_eq_left hs]
    refine ⟨clipped_monotone ..,?_⟩
    intro m
    have hs' := (H.tag s).trans hs
    simp [levels,H.ht,H.ha,hs',d]
  · rw [ite_eq_right hs]
    refine ⟨fun _ _ _ => le_rfl,?_⟩
    intro m
    have hm : (if up then H.full.floorLevel N h (s,m) else H.full.ceilLevel N k (s,m)) =
        if m ≤ F (P.cell s) then ⊤ else ⊥ := by
      cases up <;> simp [F,floorLevel,ceilLevel,full,H.ht]
    simp only [H.tag,hs,ite_false,hm]
    split
    · rename_i hl
      exact (row_top _ (B.det j) _ _ (fun _ => hl)).symm
    · rename_i hl
      exact (row_bot _ _ _ (fun _ => not_le.mp hl)).symm

variable [Fintype J]


def phase (N h k : ℕ) :=
  batch true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) Finset.univ.toList ++
  batch false (fun x : S × ℕ => B.tag x.1) (B.levels N k k)
    (H.full.ceilLevel N k) Finset.univ.toList

theorem phase_output (N h k : ℕ) (hh : h ≤ k)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h) :
    ((H.phase N h k).foldl Chain.step A).output = B.levels N k k := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact H.floor _ _ _)
  rw [phase,List.foldl_append]
  apply batch_complete
  · rw [hi]; exact hdec
  · rw [hi]; exact H.ceil _ _ _

def schedule (N w : ℕ) : ℕ → List (Bool × (S × ℕ → Submodule K (Space K N)))
  | 0 => []
  | r+1 => schedule N w r ++ H.phase N (r*w) ((r+1)*w)

theorem schedule_output (N w r : ℕ) :
    ((H.schedule N w r).foldl Chain.step (Chain.start (B.levels N 0 0))).output =
      B.levels N (r*w) (r*w) := by
  induction r with
  | zero => rw [schedule,List.foldl_nil,Chain.output_start,zero_mul]
  | succ r ih =>
    rw [schedule,List.foldl_append]
    exact H.phase_output N _ _ (Nat.mul_le_mul_right w (Nat.le_succ r)) _ ih

theorem schedule_length (N w r : ℕ) :
    (H.schedule N w r).length = r*(2*Fintype.card J) := by
  induction r with
  | zero => simp [schedule]
  | succ r ih =>
    rw [schedule,List.length_append,ih,Nat.succ_mul]
    simp [phase,batch]
    ring

/-- The actual fixed subquotient, before introducing scalar sources and sinks. -/
def complete (r w : ℕ) :=
  (H.schedule (r*w) w r).foldl Chain.step (Chain.start (B.levels (r*w) 0 0))

theorem complete_output (r w : ℕ) :
    (H.complete r w).output = B.levels (r*w) (r*w) (r*w) :=
  H.schedule_output (r*w) w r

theorem complete_degree (r w : ℕ) :
    finrank K (H.complete r w).U = (1+r*(2*Fintype.card J))*(2*(r*w)+1) := by
  unfold complete
  rw [Chain.run_dim,schedule_length,add_mul,one_mul]
  change finrank K (Space K (r*w)) + _ = _
  simp [Space]


include hz in
theorem scheduled_phase (h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (hc : A.Powered (B.levels N 0 0) (Supply P N Z)) :
    ((H.phase N h k).foldl Chain.step A).Powered (B.levels N 0 0) (Supply P N Z) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact H.floor _ _ _)
  have hp := hc.batch true (fun x => B.tag x.1) (B.levels N h k) (H.full.floorLevel N h)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hA]; exact hinc)
    (by rw [hA]; exact H.floor _ _ _)
    (fun j => H.aux N Z hz true j h k hk)
    (by intro j; rw [hA]; exact H.aux N Z hz true j h h (hh.trans hk))
  rw [phase,List.foldl_append]
  refine hp.batch false _ _ _ _ (Finset.nodup_toList _) ?_ ?_ ?_ ?_
  · rw [hi]; exact hdec
  · rw [hi]; exact H.ceil _ _ _
  · exact fun j => H.aux N Z hz false j k k hk
  · intro j; rw [hi]; exact H.aux N Z hz false j h k hk

include hz in
theorem scheduled (r w : ℕ) (h : r*w ≤ N) :
    ((H.schedule N w r).foldl Chain.step
      (Chain.start (B.levels N 0 0))).Powered (B.levels N 0 0) (Supply P N Z) := by
  induction r with
  | zero => exact Chain.powered_start _ _
  | succ r ih =>
    rw [schedule,List.foldl_append]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact H.scheduled_phase N Z hz _ _ hi h _ (H.schedule_output N w r) (ih (hi.trans h))

theorem supplied (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    let N := r*w
    let M := H.complete r w
    ∃ (us vs : List (M.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Route M.input ⊤ ⊥ us ts ∧
      Route M.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, Supply P N Z T) ∧ (∀ T ∈ xs ++ ys, Supply P N Z T) ∧
      ts.length = 1 + r*(2*Fintype.card J) ∧ xs.length + ys.length = r*(2*Fintype.card J) ∧
      ∀ (e : Energy (Space K N)) (x : M.U),
        Chain.work e vs x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N M
  have h : (H.complete r w).Powered (B.levels N 0 0) (Supply P N Z) :=
    H.scheduled N Z hZ r w le_rfl
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hd,ht,hg,hn⟩ := h
  have hp := hd.route
  rw [H.complete_output] at hp
  have hf (ls : List (S × ℕ → Submodule K (Space K N))) (hl : Path M.input ⊤ ⊥ ls) :
      ls.length = 1 + r*(2*Fintype.card J) := by
    have hh := hl.length
    rw [finrank_bot,add_zero,finrank_top] at hh
    have hd' : finrank K (Space K N) = 2*(r*w)+1 := by simp [Space,N]
    rw [hd',show finrank K M.U = _ from H.complete_degree r w] at hh
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hh
  have hlen := hf _ hp.path
  rw [List.length_append,List.length_cons] at hlen
  have hl : xs.length + ys.length = r*(2*Fintype.card J) := by omega
  rw [hl] at hn
  refine ⟨_,_,_,_,_,hi,hp,?_,hg,hf _ hi.path,hl,hn⟩
  intro T hT
  rcases List.mem_cons.mp hT with rfl|h
  · exact H.initial N Z hZ
  · exact ht _ h



theorem exact_phase (N h k : ℕ) (hh : h ≤ k)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h) :
    A.Exact (H.phase N h k) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact H.floor _ _ _)
  rw [phase]
  refine Chain.Exact.append (Chain.exact_batch _ _ _ _ _ _ ?_ ?_) ?_
  · rw [hA]; exact hinc
  · rw [hA]; exact H.floor _ _ _
  · refine Chain.exact_batch _ _ _ _ _ _ ?_ ?_
    · rw [hi]; exact hdec
    · rw [hi]; exact H.ceil _ _ _

theorem schedule_volume (N w r : ℕ) :
    (Chain.start (B.levels N 0 0)).Exact (H.schedule N w r) := by
  induction r with
  | zero => exact True.intro
  | succ r ih =>
    rw [schedule]
    exact ih.append (H.exact_phase N _ _ (Nat.mul_le_mul_right _ (Nat.le_succ r))
      _ (H.schedule_output N w r))


end
end Erdos137.Scalar.Sink.Envelope
