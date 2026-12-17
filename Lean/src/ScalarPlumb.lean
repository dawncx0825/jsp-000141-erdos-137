import ScalarCircuit
import ScalarSource

/- The two-stage sinks, including their actual scalar maps. A target
line can occur at any position of the output flag. -/
namespace Erdos137.Scalar.Sink
open Module Submodule
noncomputable section
variable {K S J X : Type} [Field K]
  {ts xs ys : List (S ⊕ X → ℕ)} {n : ℕ}

namespace Phase
variable (P : Phase S J X)

def spare (w i : ℕ) : S ⊕ X → ℕ := fun z =>
  P.fresh w i z + Sum.elim (P.excess w i) 0 z

def feeds (w k : ℕ) := (List.range k).map (P.fresh w)
def outputs (w k : ℕ) := (List.range k).map (P.spare w)

theorem run (w k : ℕ)
    (h : Nonempty (Circuit K (S ⊕ X) ts (xs ++ P.current w 0 :: ys) n)) :
    Nonempty (Circuit K (S ⊕ X) (ts ++ P.feeds w k)
      ((xs ++ P.outputs w k) ++ P.current w k :: ys) (n+k)) := by
  induction k with
  | zero => simpa [feeds,outputs] using h
  | succ k ih =>
    have hm : P.current w k ⊓ P.fresh w k = P.current w (k+1) :=
      funext fun z => (P.exchange w k z).1
    have hx : P.current w k ⊔ P.fresh w k = P.spare w k :=
      funext fun z => (P.exchange w k z).2
    have he := Circuit.insert (xs := xs ++ P.outputs w k) (ys := ys) ih (P.fresh w k)
    rw [hm,hx] at he
    simpa [feeds,outputs,List.range_succ,List.append_assoc,Nat.add_assoc] using he

end Phase

namespace Flow
variable (P : Flow S J X)

def inputs (w k : ℕ) := P.feeds w k ++ P.lower.feeds w k
def residues (w k : ℕ) := P.outputs w k ++ P.lower.outputs w k ++ [P.outlet]

theorem run (w k : ℕ) (hk : ∀ j, P.a j ≤ k*w)
    (h : Nonempty (Circuit K (S ⊕ X) ts (xs ++ P.inlet :: ys) n)) :
    Nonempty (Circuit K (S ⊕ X) (ts ++ P.inputs w k)
      (xs ++ P.residues w k ++ ys) (n+2*k)) := by
  rw [← P.start w] at h
  have h1 := P.toPhase.run w k (xs := xs) (ys := ys) h
  rw [P.middle w k hk] at h1
  have h2 := P.lower.run w k (xs := xs ++ P.outputs w k) (ys := ys) h1
  rw [P.stop_at w k hk] at h2
  simpa [inputs,residues,List.append_assoc,two_mul,Nat.add_assoc] using h2

theorem counts (w k : ℕ) :
    (P.inputs w k).length = 2*k ∧ (P.residues w k).length = 2*k+1 := by
  simp [inputs,residues,Phase.feeds,Phase.outputs,two_mul,Nat.add_assoc]

end Flow
end
end Erdos137.Scalar.Sink
