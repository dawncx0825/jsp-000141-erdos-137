import ScalarPlumb

/- Actual source and sink circuits. The source leaves the requested
line as its last block and absorbs each of the two surplus lines by
a separate sink. It takes exactly 4k+2 elementary comparisons. -/
namespace Erdos137.Scalar.Sink.Request
noncomputable section
variable {K S J X : Type} [Field K] (R : Request S J X)

def inputs (w k : ℕ) :=
  [R.coreZ,R.highPacket,R.lowPacket] ++ R.first.inputs w k ++ R.second.inputs w k

def residues (w k : ℕ) := R.first.residues w k ++ R.second.residues w k

theorem source_circuit (w k : ℕ) (h : 2*R.Z ≤ k*w) :
    Nonempty (Circuit K (S ⊕ X) (R.inputs w k)
      (R.residues w k ++ [R.sink.inlet]) (4*k+2)) := by
  have ha : R.coreZ ⊔ R.highPacket = R.first.inlet := funext (fun x => (R.first_step x).2)
  have hb : R.coreZ ⊓ R.highPacket = R.carry := funext (fun x => (R.first_step x).1)
  have hc : R.carry ⊔ R.lowPacket = R.second.inlet := funext (fun x => (R.second_step x).2)
  have hd : R.carry ⊓ R.lowPacket = R.sink.inlet := funext (fun x => (R.second_step x).1)
  have h1 := Circuit.insert (p := R.coreZ) (xs := []) (ys := [])
    (Circuit.start (K := K) R.coreZ) R.highPacket
  rw [ha,hb] at h1
  have h2 := Circuit.insert (p := R.carry) (xs := [R.first.inlet]) (ys := []) h1 R.lowPacket
  rw [hc,hd] at h2
  have h3 := R.first.run w k (xs := []) (ys := [R.second.inlet,R.sink.inlet])
    (fun _ => show R.Z ≤ k*w by omega) h2
  have h4 := R.second.run w k (xs := R.first.residues w k) (ys := [R.sink.inlet])
    (fun j => (R.cap_second j).trans h) h3
  rw [show 4*k+2 = 0+1+1+2*k+2*k by omega]
  exact h4

theorem sink_circuit (w k : ℕ) (h : 2*R.Z ≤ k*w) :
    Nonempty (Circuit K (S ⊕ X) (R.sink.inlet :: R.sink.inputs w k)
      (R.sink.residues w k) (2*k)) := by
  have hs := R.sink.run w k (xs := []) (ys := []) (fun j =>
    (R.cap j).trans (show R.Z ≤ k*w by omega)) (Circuit.start (K := K) R.sink.inlet)
  simpa using hs

theorem counts (w k : ℕ) :
    (R.inputs w k).length = 4*k+3 ∧ (R.residues w k).length = 4*k+2 ∧
    (R.sink.inputs w k).length = 2*k ∧ (R.sink.residues w k).length = 2*k+1 := by
  have h1 := R.first.counts w k
  have h2 := R.second.counts w k
  have h3 := R.sink.counts w k
  simp only [inputs,residues,List.length_append,List.length_cons,List.length_nil]
  omega

end
end Erdos137.Scalar.Sink.Request
