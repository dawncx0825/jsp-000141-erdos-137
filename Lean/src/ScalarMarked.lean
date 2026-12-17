import ScalarBoards
import ScalarCoreAverage

/- Strengthened form of the envelope construction retaining the actual
cell assigned to each slot. In particular the orbit rule is evaluated
on that cell when an auxiliary packet is restricted to the core. -/
namespace Erdos137.Scalar.Sink.Envelope
open Module Submodule Setting Finset
noncomputable section
variable {K S C J X : Type} [Field K] {P : Chart S C J X} {B : Setting K S J}
  (H : Envelope P B) (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z)

include hz in
theorem marked_initial : Ticket P N Z True (B.levels N 0 0) := by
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
  refine ⟨fun _ => R,fun i => ⟨rfl,rfl,fun _ => rfl,fun _ _ _ _ _ => rfl⟩,1,by simp,?_⟩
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
theorem marked_aux (up : Bool) (j : J) (h k : ℕ) (hk : k ≤ N) :
    Ticket P N Z True (fun x => if B.tag x.1 = j then B.levels N h k x else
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
  refine ⟨R,fun i =>
    ⟨rfl,rfl,fun _ => rfl,fun s z hs => P.make_match up j F (Q i) Z (hl i) hf (hq i) s z hs⟩,B.A j,B.det j,?_⟩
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

include hz in
theorem marked_counted_phase (h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (v : S → S → ℝ)
    (hc : A.Ledger (B.levels N 0 0) (Ticket P N Z True) prodCost v) :
    ((H.phase N h k).foldl Chain.step A).Ledger (B.levels N 0 0) (Ticket P N Z True)
      prodCost (v + H.phaseValue N h k) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact H.floor _ _ _)
  have hp := hc.batch true (fun x => B.tag x.1) (B.levels N h k) (H.full.floorLevel N h)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hA]; exact hinc)
    (by rw [hA]; exact H.floor _ _ _)
    (fun j => H.marked_aux N Z hz true j h k hk)
    (by intro j; rw [hA]; exact H.marked_aux N Z hz true j h h (hh.trans hk))
  have hq := hp.batch false (fun x => B.tag x.1) (B.levels N k k) (H.full.ceilLevel N k)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hi]; exact hdec)
    (by rw [hi]; exact H.ceil _ _ _)
    (fun j => H.marked_aux N Z hz false j k k hk)
    (by intro j; rw [hi]; exact H.marked_aux N Z hz false j h k hk)
  rw [hA,hi,sum_map_toList,sum_map_toList,add_assoc] at hq
  rw [phase,List.foldl_append]
  exact hq

include hz in
theorem marked_counted (r w : ℕ) (h : r*w ≤ N) :
    ((H.schedule N w r).foldl Chain.step (Chain.start (B.levels N 0 0))).Ledger
      (B.levels N 0 0) (Ticket P N Z True) prodCost
        (∑ l ∈ range r, H.phaseValue N (l*w) ((l+1)*w)) := by
  induction r with
  | zero =>
    rw [sum_range_zero]
    exact Chain.ledger_start _ _ _
  | succ r ih =>
    rw [schedule,List.foldl_append,sum_range_succ]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact H.marked_counted_phase N Z hz _ _ hi h _ (H.schedule_output N w r) _ (ih (hi.trans h))

theorem marked_paid (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    (H.complete r w).Ledger (B.levels (r*w) 0 0) (Ticket P (r*w) Z True)
      prodCost (fun s z => H.cost s z r w) := by
  rw [← H.counted_total]
  exact H.marked_counted (r*w) Z hZ r w le_rfl

theorem marked_account (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    let N := r*w
    let M := H.complete r w
    ∃ (us vs : List (M.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Route M.input ⊤ ⊥ us ts ∧
      Route M.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, Ticket P N Z True T) ∧ (∀ T ∈ xs ++ ys, Ticket P N Z True T) ∧
      ts.length = 1 + r*(2*Fintype.card J) ∧ xs.length + ys.length = r*(2*Fintype.card J) ∧
      ((ts.map prodCost).sum - ((xs ++ ys).map prodCost).sum =
        prodCost (B.levels N 0 0) + (fun s z => H.cost s z r w)) ∧
      ∀ (e : Energy (Space K N)) (x : M.U),
        Chain.work e vs x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N M
  have h := H.marked_paid r w Z hZ
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hd,ht,hg,hv,hn⟩ := h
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
  refine ⟨_,_,_,_,_,hi,hp,?_,hg,hf _ hi.path,hl,?_,hn⟩
  · intro T hT
    rcases List.mem_cons.mp hT with rfl|h
    · exact H.marked_initial N Z hZ
    · exact ht _ h
  · rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,add_sub_assoc,hv]


end
end Erdos137.Scalar.Sink.Envelope

namespace Erdos137.Scalar.Sink.Family
open Erdos137.Relative
open scoped Classical
noncomputable section
variable {G K M : Type} [Field K] {X : ℕ} (F : Family G K M X) (r w : ℕ)

theorem marked (Z : ℕ) (hz : 32*(r*w) ≤ Z) : F.Recorded r w Z True (F.values r w) := by
  intro m
  exact ((F.slice m).envelope (F.A m) (F.det m)).marked_account r w Z
    ((F.slice m).cap (F.A m) (F.det m) _ _ hz)

end
end Erdos137.Scalar.Sink.Family
