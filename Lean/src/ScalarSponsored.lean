import ScalarRequest
import ScalarMeter

/- All auxiliary packets requested at the actual exchange stages are
available from the scalar mechanism. The source and sink statements
use the same class matrix and the same height cap. -/
namespace Erdos137.Scalar.Sink
open Module Submodule Setting
noncomputable section
variable {K S C J X : Type} [Field K] [DecidableEq J] [Fintype J]
  {P : Chart S C J X} {B : Setting K S J} (H : Align P B)
  (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z)

namespace Align
include hz in
theorem scheduled_phase (h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (hc : A.Powered (B.levels N 0 0) (Supply P N Z)) :
    ((B.phase N h k).foldl Chain.step A).Powered (B.levels N 0 0) (Supply P N Z) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (B.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact B.floor_le _ _ _)
  have hp := hc.batch true (fun x => B.tag x.1) (B.levels N h k) (B.floorLevel N h)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hA]; exact hinc)
    (by rw [hA]; exact B.floor_le _ _ _)
    (fun j => H.aux N Z hz true j h k hk)
    (by intro j; rw [hA]; exact H.aux N Z hz true j h h (hh.trans hk))
  rw [phase,List.foldl_append]
  refine hp.batch false _ _ _ _ (Finset.nodup_toList _) ?_ ?_ ?_ ?_
  · rw [hi]; exact hdec
  · rw [hi]; exact B.le_ceil _ _ _
  · exact fun j => H.aux N Z hz false j k k hk
  · intro j; rw [hi]; exact H.aux N Z hz false j h k hk

include hz in
theorem scheduled (r w : ℕ) (h : r*w ≤ N) :
    ((B.schedule N w r).foldl Chain.step
      (Chain.start (B.levels N 0 0))).Powered (B.levels N 0 0) (Supply P N Z) := by
  induction r with
  | zero => exact Chain.powered_start _ _
  | succ r ih =>
    rw [schedule,List.foldl_append]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact H.scheduled_phase N Z hz _ _ hi h _ (B.schedule_output N w r) (ih (hi.trans h))

theorem supplied (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    let N := r*w
    let M := B.complete r w
    ∃ (us vs : List (M.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Route M.input ⊤ ⊥ us ts ∧
      Route M.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, Supply P N Z T) ∧ (∀ T ∈ xs ++ ys, Supply P N Z T) ∧
      ts.length = 1 + r*(2*Fintype.card J) ∧ xs.length + ys.length = r*(2*Fintype.card J) ∧
      ∀ (e : Energy (Space K N)) (x : M.U),
        Chain.work e vs x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N M
  have h : (B.complete r w).Powered (B.levels N 0 0) (Supply P N Z) :=
    H.scheduled N Z hZ r w le_rfl
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hd,ht,hg,hn⟩ := h
  have hp := hd.route
  rw [B.complete_output] at hp
  have hf (ls : List (S × ℕ → Submodule K (Space K N))) (hl : Path M.input ⊤ ⊥ ls) :
      ls.length = 1 + r*(2*Fintype.card J) := by
    have hh := hl.length
    rw [finrank_bot,add_zero,finrank_top] at hh
    have hd' : finrank K (Space K N) = 2*(r*w)+1 := by simp [Space,N]
    rw [hd',show finrank K M.U = _ from B.complete_degree r w] at hh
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

end Align

omit [DecidableEq J] [Fintype J] in
theorem Supply.metric [NumberField K] [NumberField.IsTotallyComplex K]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {L : S × ℕ → Submodule K (Space K N)}
    (h : Supply P N Z L) (E : NumberField.InfinitePlace K → (Fin (2*N+1) → ℂ) ≃ₗ[ℂ] U) :
    ∃ (R : Fin (2*N+1) → Request S C X)
      (Y : ℕ → Matrix (Fin (2*N+1)) (Fin (2*N+1)) K),
      (∀ i, (R i).Z = Z ∧ (R i).D = P.D ∧ ∀ s z, P.touch s z → (R i).sink.Match s z) ∧
      ∀ s, let q := fun i => (R i).sink.inlet (.inl s)
           (∀ k, Adapted (fun m => L (s,m)) q (Y k)) ∧
           ∀ v m, Filter.Tendsto (fun k => logVol (fun i : {i // m ≤ q i} =>
             evaluate v (E v) (Y k i.val))) Filter.atTop (nhds 0) := by
  obtain ⟨A,ha,R,hr,hq⟩ := h
  obtain ⟨Y,hy,hl⟩ := metric_rows A ha E
  refine ⟨R,Y,hr,?_⟩
  intro s q
  have he : (fun m => L (s,m)) = rowLevel A q := funext (hq s).2
  rw [he]
  exact ⟨fun k => hy k q (hq s).1,fun v m => hl v q m⟩
end
end Erdos137.Scalar.Sink
