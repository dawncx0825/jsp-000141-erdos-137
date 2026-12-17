import ScalarActual
import ScalarShare

namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {S J X : Type}

def Valid (Z : ℕ) (p : Tag J S) := (∀ j, p.1 j ≤ 2*Z) ∧ (∀ s, p.2 s ≤ 1)

theorem Phase.valid (P : Phase S J X) (w k Z : ℕ) (h : ∀ j, P.a j ≤ 2*Z) :
    ∀ p ∈ P.inTags w k, Valid Z p := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  refine ⟨?_,fun _ => Nat.zero_le _⟩
  intro j
  have hs := line_step _ _ w i (P.le j)
  exact hs.2.1.trans (hs.2.2.1.trans (h j))

theorem Flow.valid (P : Flow S J X) (w k Z : ℕ) (h : ∀ j, P.a j ≤ 2*Z) :
    ∀ p ∈ P.inList w k, Valid Z p := by
  intro p hp
  exact (List.mem_append.mp hp).elim (P.toPhase.valid w k Z h p)
    (P.lower.valid w k Z (fun j => (P.le j).trans (h j)) p)

namespace Request
variable (R : Request S J X)

theorem source_valid (w k : ℕ) : ∀ p ∈ R.inList w k, Valid R.Z p := by
  intro p hp
  simp only [inList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ((rfl|rfl|rfl)|h)|h
  · exact ⟨fun _ => Nat.zero_le _,fun _ => le_rfl⟩
  · exact ⟨fun j => (R.cap j).trans (show R.Z ≤ 2*R.Z by omega),fun _ => Nat.zero_le _⟩
  · exact ⟨fun j => ((R.le j).trans (R.cap j)).trans (show R.Z ≤ 2*R.Z by omega),
      fun s => by change R.flag s ≤ 1; unfold flag; split <;> decide⟩
  · exact R.first.valid w k R.Z (fun _ => show R.Z ≤ 2*R.Z by omega) p h
  · exact R.second.valid w k R.Z R.cap_second p h

theorem sink_valid (w k : ℕ) : ∀ p ∈ R.sink.inList w k, Valid R.Z p :=
  R.sink.valid w k R.Z (fun j => (R.cap j).trans (show R.Z ≤ 2*R.Z by omega))

theorem circuits (K : Type) [Field K] (w k : ℕ) (h : 2*R.Z ≤ k*w) :
    Nonempty (Circuit K (S ⊕ X)
      ((R.inList w k).map (decode R.tag R.D R.Z))
      ((R.outList w k).map (decode R.tag R.D 1) ++ [R.sink.inlet]) (4*k+2)) ∧
    Nonempty (Circuit K (S ⊕ X)
      (R.sink.inlet :: (R.sink.inList w k).map (decode R.tag R.D R.Z))
      ((R.sink.outList w k).map (decode R.tag R.D 1)) (2*k)) := by
  have hi : (R.sink.inList w k).map (decode R.tag R.D R.Z) = R.sink.inputs w k :=
    R.sink.in_eq w k R.Z
  have ho : (R.sink.outList w k).map (decode R.tag R.D 1) = R.sink.residues w k :=
    R.sink.out_eq w k
  rw [R.inputs_eq,R.outputs_eq,hi,ho]
  exact ⟨R.source_circuit _ _ h,R.sink_circuit _ _ h⟩

end Request

theorem Valid.pack [Fintype J] {Z : ℕ} {p : Tag J S} (h : Valid Z p) :
    Nonempty ((Σ j : J, Fin (p.1 j)) ↪ Fin (smallLeaves J Z)) ∧
    ∀ s, p.2 s = 0 ∨ p.2 s = 1 := by
  refine ⟨leaf_space _ _ h.1,?_⟩
  intro s
  have := h.2 s
  omega

end
end Erdos137.Scalar.Sink
