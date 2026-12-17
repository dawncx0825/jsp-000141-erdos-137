import ScalarValid

/- Exact pairwise balance on the actual source and sink lists. For a
diagonal pair all charges vanish, so squared orders are conserved. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {S J X : Type}

def dot (s z : S) (f : S → ℕ) := f s * f z

def dots (s z : S) (xs : List (S → ℕ)) := (xs.map (dot s z)).sum

theorem dots_append (s z : S) (xs ys : List (S → ℕ)) :
    dots s z (xs ++ ys) = dots s z xs + dots s z ys := by simp [dots]

theorem dots_cons (s z : S) (x : S → ℕ) (xs : List (S → ℕ)) :
    dots s z (x :: xs) = dot s z x + dots s z xs := by simp [dots]

theorem compare_dot (s z : S ⊕ X) (a b low high : S ⊕ X → ℕ)
    (h : ∀ x, min (a x) (b x) = low x ∧ max (a x) (b x) = high x) :
    dot s z low + dot s z high = dot s z a + dot s z b + edge a b s z := by
  simpa only [dot,(h s).1,(h z).1,(h s).2,(h z).2,edge] using
    cross_id (a s) (b s) (a z) (b z)

theorem Phase.dot_balance (P : Phase S J X) (w k : ℕ) (s z : S ⊕ X) :
    dot s z (P.current w 0) + dots s z (P.feeds w k) + P.charge w k s z =
    dots s z (P.outputs w k) + dot s z (P.current w k) := by
  induction k with
  | zero => simp [feeds,outputs,dots,charge]
  | succ k ih =>
    have hs := compare_dot s z (P.current w k) (P.fresh w k)
      (P.current w (k+1)) (P.spare w k) (P.exchange w k)
    simp only [feeds,outputs,dots,charge,List.range_succ,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,sum_range_succ] at ih ⊢
    omega

theorem Flow.dot_balance (P : Flow S J X) (w k : ℕ) (hk : ∀ j, P.a j ≤ k*w)
    (s z : S ⊕ X) :
    dot s z P.inlet + dots s z (P.inputs w k) + P.edges w k s z =
      dots s z (P.residues w k) := by
  have h1 := P.toPhase.dot_balance w k s z
  have h2 := P.lower.dot_balance w k s z
  rw [P.start,P.middle w k hk] at h1
  rw [P.stop_at w k hk] at h2
  simp only [inputs,residues,dots_append,edges,
    show dots s z [P.outlet] = dot s z P.outlet by simp [dots]]
  omega

namespace Request
variable (R : Request S J X)

theorem source_balance (w k : ℕ) (hk : 2*R.Z ≤ k*w) (s z : S ⊕ X) :
    dots s z (R.inputs w k) + R.sourceEdges w k s z =
      dots s z (R.residues w k) + dot s z R.sink.inlet := by
  have h1 := compare_dot s z R.coreZ R.highPacket R.carry R.first.inlet R.first_step
  have h2 := compare_dot s z R.carry R.lowPacket R.sink.inlet R.second.inlet R.second_step
  have h3 := R.first.dot_balance w k (fun _ => show R.Z ≤ k*w by omega) s z
  have h4 := R.second.dot_balance w k (fun j => (R.cap_second j).trans hk) s z
  simp only [inputs,residues,dots_append,dots_cons,sourceEdges]
  rw [show dots s z [] = 0 by rfl]
  omega

theorem sink_balance (w k : ℕ) (hk : 2*R.Z ≤ k*w) (s z : S ⊕ X) :
    dot s z R.sink.inlet + dots s z (R.sink.inputs w k) + R.sink.edges w k s z =
      dots s z (R.sink.residues w k) :=
  R.sink.dot_balance w k (fun j => (R.cap j).trans (show R.Z ≤ k*w by omega)) s z

end Request
end
end Erdos137.Scalar.Sink
