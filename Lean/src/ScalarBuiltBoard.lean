import ScalarBuilt
import ScalarBoardBudget

namespace Erdos137.Scalar.Sink.Envelope
open Module Submodule Setting Finset
noncomputable section
variable {K S C J X : Type} [Field K] {P : Chart S C J X} {B : Setting K S J}
  (H : Envelope P B) (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z) [DecidableEq J] [Fintype J]

include hz in
theorem recorded_counted_phase (h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (v : S → S → ℝ)
    (hc : A.Logbook (B.levels N 0 0) (Ticket P N Z True) prodCost v) :
    ((H.phase N h k).foldl Chain.step A).Logbook (B.levels N 0 0) (Ticket P N Z True)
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
theorem recorded_counted (r w : ℕ) (h : r*w ≤ N) :
    ((H.schedule N w r).foldl Chain.step (Chain.start (B.levels N 0 0))).Logbook
      (B.levels N 0 0) (Ticket P N Z True) prodCost
        (∑ l ∈ range r, H.phaseValue N (l*w) ((l+1)*w)) := by
  induction r with
  | zero =>
    rw [sum_range_zero]
    exact Chain.logbook_start _ _ _
  | succ r ih =>
    rw [schedule,List.foldl_append,sum_range_succ]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact H.recorded_counted_phase N Z hz _ _ hi h _ (H.schedule_output N w r) _ (ih (hi.trans h))

theorem recorded_paid (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    (H.complete r w).Logbook (B.levels (r*w) 0 0) (Ticket P (r*w) Z True)
      prodCost (fun s z => H.cost s z r w) := by
  rw [← H.counted_total]
  exact H.recorded_counted (r*w) Z hZ r w le_rfl

theorem recorded_account (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    let N := r*w
    let M := H.complete r w
    ∃ (us fs gs : List (M.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Chain.Built M us fs gs ts xs ys ∧
      Route M.input ⊤ ⊥ us ts ∧
      Route M.input ⊤ ⊥ (fs ++ M.read :: gs) (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, Ticket P N Z True T) ∧ (∀ T ∈ xs ++ ys, Ticket P N Z True T) ∧
      ts.length = 1 + r*(2*Fintype.card J) ∧ xs.length + ys.length = r*(2*Fintype.card J) ∧
      ((ts.map prodCost).sum - ((xs ++ ys).map prodCost).sum =
        prodCost (B.levels N 0 0) + (fun s z => H.cost s z r w)) ∧
      ∀ (e : Energy (Space K N)) (x : M.U),
        Chain.work e (fs ++ M.read :: gs) x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N M
  have h := H.recorded_paid r w Z hZ
  obtain ⟨us,fs,gs,ts,xs,ys,hb,hi,hd,ht,hg,hv,hn⟩ := h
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
  refine ⟨_,_,_,_,_,_,hb,hi,hp,?_,hg,hf _ hi.path,hl,?_,hn⟩
  · intro T hT
    rcases List.mem_cons.mp hT with rfl|h
    · exact H.marked_initial N Z hZ
    · exact ht _ h
  · rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,add_sub_assoc,hv]


end
end Erdos137.Scalar.Sink.Envelope

namespace Erdos137.Scalar.Sink.Cyclotomic
open Erdos137.Relative Setting NumberField Erdos137.Shift.Band Module
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

def BuiltBoard (r w : ℕ) (b : Prop) (p : (family hζ hm hx hF Y A hd).Table)
    (m : Clusters hζ) (Q : Lines (Fiber hζ hF m) (orbit hm hx m.val) Y Z) : Prop :=
       let C := family hζ hm hx hF Y A hd
       let N := r*w
       let B := (C.slice m).setting (C.A m) (C.det m)
       let U := C.unit r w m
       let j := Fintype.card (C.J m)
       ∃ (us fs gs : List (U.U →ₗ[E] Space E N))
         (ts xs ys : List (Row E (C.J m × Cell X) N)),
         Chain.Built U us fs gs ts xs ys ∧
         Route U.input ⊤ ⊥ us ts ∧ Route U.input ⊤ ⊥ (fs ++ U.read :: gs) (xs ++ B.levels N N N :: ys) ∧
         ts.length = 1+r*(2*j) ∧ xs.length+ys.length = r*(2*j) ∧
         (∀ (e : Energy (Space E N)) (x : U.U),
           Chain.work e (fs ++ U.read :: gs) x ≤ 4^(r*(2*j))*Chain.work e us x) ∧
         ∀ t : ℝ, (reset Q t).Tracks (C.slice m).chart b ts (xs ++ ys) ∧
           (reset Q t).dot (spanLines r (2*N) j) = p m

def BuiltDisplay (r w : ℕ) (b : Prop) (p : (family hζ hm hx hF Y A hd).Table)
    (Q : Boards hζ hm hx hF Y Z) : Prop :=
  ∀ m, BuiltBoard hζ hm hx hF Y A hd r w b p m (Q m)

set_option maxHeartbeats 1600000

variable {hζ hm hx hF Y A hd} in
theorem BuiltDisplay.display {b : Prop} {p : (family hζ hm hx hF Y A hd).Table}
    {Q : Boards hζ hm hx hF Y Z} (h : BuiltDisplay hζ hm hx hF Y A hd r w b p Q) :
    Display hζ hm hx hF Y A hd r w b p Q := by
  intro m
  obtain ⟨us,fs,gs,ts,xs,ys,_,hi,ho,hb⟩ := h m
  exact ⟨us,_,ts,xs,ys,hi,ho,hb⟩

theorem built_boards (r w Z : ℕ) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    ∃ Q : Boards hζ hm hx hF Y Z, BuiltDisplay hζ hm hx hF Y A hd r w True (C.values r w) Q := by
  intro C
  suffices H : ∀ m, ∃ Q, BuiltBoard (Z:=Z) hζ hm hx hF Y A hd r w True (C.values r w) m Q by
    choose Q hQ using H
    exact ⟨Q,hQ⟩
  intro m
  obtain ⟨us,fs,gs,ts,xs,ys,hb,hi,ho,ht,hg,hl,hl',he,hn⟩ :=
    ((C.slice m).envelope (C.A m) (C.det m)).recorded_account r w Z
      ((C.slice m).cap (C.A m) (C.det m) _ _ hz)
  obtain ⟨L,hL⟩ := Lines.track (R := orbit hm hx m.val) (Y := Y) rfl ht hg
  refine ⟨L,us,fs,gs,ts,xs,ys,hb,hi,ho,hl,hl',hn,fun t => ⟨hL.reset_at t,?_⟩⟩
  refine ((hL.reset_at t).dot_eq _ ?_ ?_).trans he
  · rw [hl]; exact le_rfl
  · rw [List.length_append,hl']
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

variable [IsTotallyReal F] [IsTotallyComplex E]

theorem exchange_built (hX : 9 ≤ X) (ho : M%2=1) (r w Z : ℕ)
    (hr : 0 < r) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    let n := 2*(r*w)
    let d := (finrank F E:ℝ)
    ∃ p, C.Receipts r w Z p ∧ ∃ Q : Boards hζ hm hx hF Y Z,
      BuiltDisplay hζ hm hx hF Y A hd r w True p Q ∧
      average C p ≤ 2*d*(n+1)*n^2*(Trace.profile X).A +
        index n/2*edgeVolume F E + Core.mesh r*(2*d)*index n := by
  intro C n d
  obtain ⟨T,hT⟩ := built_boards hζ hm hx hF Y A hd r w Z hz
  exact ⟨C.values r w,C.receipts r w Z hz,T,hT,
    average_le C hF hX r w hr (compatible hζ hm hx hF Y A hd ho)⟩

end
end Erdos137.Scalar.Sink.Cyclotomic
