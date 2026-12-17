import UpLineFee
import ScalarBoards

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Module Submodule LinearMap Finset
open scoped Classical
noncomputable section
variable {S K U V : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V]
  {L : S → Submodule K U} {A B : Submodule K U} {xs : List (S → Submodule K V)}

theorem path_rank (p : Erdos137.Scalar.Path L A B xs) (s : S) :
    (xs.map (fun X => (finrank K (X s):ℝ))).sum + finrank K ↥(B ⊓ L s) =
      (finrank K ↥(A ⊓ L s):ℝ) := by
  induction p with
  | nil => simp
  | @cons A B C X xs f h hB hX _ ih =>
    let W := A ⊓ L s
    have he := (f.comp W.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq W,map_comap_subtype] at he
    have hk : W ⊓ ker f = B ⊓ L s := by unfold W; rw [inf_right_comm,hB]
    rw [hk,show W = A ⊓ L s from rfl,hX] at he
    rw [List.map_cons,List.sum_cons,add_assoc,ih,← Nat.cast_add,he]

theorem path_total (p : Erdos137.Scalar.Path L ⊤ ⊥ xs) (s : S) :
    (xs.map (fun X => (finrank K (X s):ℝ))).sum = (finrank K (L s):ℝ) := by
  have he := path_rank p s
  rw [bot_inf_eq,top_inf_eq,finrank_bot,Nat.cast_zero,add_zero] at he
  exact he

def level (m x : ℕ) : ℝ := if m < x then 1 else 0

theorem circuit_level {ts ds : List (S → ℕ)} {n : ℕ}
    (h : Nonempty (Circuit K S ts ds n)) (s : S) (m : ℕ) :
    (ts.map (fun p => level m (p s))).sum = (ds.map (fun p => level m (p s))).sum := by
  obtain ⟨C⟩ := h
  have he := (path_total C.input.path (s,m+1)).trans (path_total C.output.path (s,m+1)).symm
  have hv (q : S → ℕ) : (finrank K (scalar K q (s,m+1)):ℝ) = level m (q s) := by
    by_cases hm : m < q s
    · rw [scalar,if_pos (show m+1 ≤ q s from hm),finrank_top,Module.finrank_self,level,if_pos hm,Nat.cast_one]
    · rw [scalar,if_neg (show ¬m+1 ≤ q s from hm),finrank_bot,level,if_neg hm,Nat.cast_zero]
  simpa only [List.map_map,Function.comp_def,hv] using he

variable {J D : Type} (T R : Request S J D)

theorem net_level (w k : ℕ) (ht : 2*T.Z ≤ k*w) (hr : 2*R.Z ≤ k*w)
    (s : S ⊕ D) (m : ℕ) :
    let f := fun p : S ⊕ D → ℕ => level m (p s)
    ((T.inputs w k ++ R.sink.inputs w k).map f).sum =
      ((T.residues w k ++ R.sink.residues w k).map f).sum +
      (level m (T.sink.inlet s) - level m (R.sink.inlet s)) := by
  intro f
  have ht' := circuit_level (T.source_circuit (K:=ℚ) w k ht) s m
  have hr' := circuit_level (R.sink_circuit (K:=ℚ) w k hr) s m
  unfold f
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero] at ht' hr' ⊢
  linarith only [ht',hr']

end
end Erdos137.Up
#print axioms Erdos137.Up.path_total
#print axioms Erdos137.Up.net_level
