import GeomSweepEnds

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (x : ((G.mux P).grid g n).Assign b)
  (a : disk G P g m hk v n)
variable {q : ℕ}

def slotVal (i : Selected (pin G D m) n) (j : ℕ) : ℂ :=
  if hj : j < n+2 then
    let q := beginAt (pin G D m) i + j
    run (rightMat G P g m hk v n q) (sol G P g m hk v τ b x a q)
      ⟨(i,⟨j,hj⟩),rfl⟩
  else τ (Device.lastValue (G.mux P) g x i)

theorem slot_view (i : Edge G (D := D) m n q) :
    slotVal G P g m hk v τ b x a i.val.1 i.val.2.val =
      run (rightMat G P g m hk v n q) (sol G P g m hk v τ b x a q) i := by
  rcases i with ⟨⟨i,j⟩,he⟩
  change beginAt (pin G D m) i + j.val = q at he
  subst q
  exact dite_eq_left j.isLt

theorem slot_start (i : Selected (pin G D m) n) :
    slotVal G P g m hk v τ b x a i 0 =
    (state G P g m hk v τ b x a (beginAt (pin G D m) i)).W i := by
  let k : Edge G (D := D) m n (beginAt (pin G D m) i) := ⟨(i,0),rfl⟩
  exact (slot_view G P g m hk v τ b x a k).trans <| (right_start G P g m hk v _ k rfl).trans <|
    ((state_live G P g m hk v τ b x a (Device.early k) k).trans
      (transfer_start G m hk v _ k rfl)).symm

def carrier (q : ℕ) : Vec (Edge G (D := D) m n q) :=
  fun i => slotVal G P g m hk v τ b x a i.val.1 (i.val.2.val + 1)

private theorem node_view {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (e : S × I ↪ J) (N : Node I) (x : Vec J) (s : S) :
    Layer.view e (run (Layer.node e (fun _ => N)).T x) s =
      run N.T (Layer.view e x s) :=
  Layer.block_view e (fun _ => N.T) 1 x s

set_option maxHeartbeats 600000 in
theorem pass_carrier (s : part G D n q) :
    Layer.view (entry G (D := D) m n q)
      (run (leftMat G P g m hk v n q) (carrier G P g m hk v τ b x a q)) s =
    Layer.view (exitAt G (D := D) m n q)
      (run (liveNode G (D := D) m hk v n (q+1)).T (sol G P g m hk v τ b x a (q+1))) s := by
  refine Eq.trans ?_ (node_view (exitAt G (D := D) m n q) (pieceSplit G m hk v).node
    (sol G P g m hk v τ b x a (q+1)) s).symm
  have hh : Layer.view (entry G (D := D) m n q) (carrier G P g m hk v τ b x a q) s =
    Layer.view (exitAt G (D := D) m n q)
      (run (rightMat G P g m hk v n (q+1)) (sol G P g m hk v τ b x a (q+1))) s := by
    exact funext fun i => slot_view G P g m hk v τ b x a (exitAt G (D := D) m n q (s,i))
  have hh' := pass G P g m hk v s (carrier G P g m hk v τ b x a q)
    (sol G P g m hk v τ b x a (q+1)) (hh.trans (congrArg (fun y => Layer.view
      (exitAt G (D := D) m n q) y s) run_same))
  exact (congrArg (fun y => Layer.view (entry G (D := D) m n q) y s) run_same).trans hh'

theorem pull_carrier :
    (state G P g m hk v τ b x a (q+1)).W ∘ (liveRow (pin G D m) n q) =
      run (leftMat G P g m hk v n q) (carrier G P g m hk v τ b x a q) := by
  funext i
  by_cases hi : i.val.2.val ≤ n
  · obtain ⟨⟨s,j⟩,rfl⟩ := (first_iff (pin G D m) i).mpr hi
    let k := exitAt G (D := D) m n q (s,j)
    exact (state_live G P g m hk v τ b x a (Device.early k) k).trans
      (congrFun (pass_carrier G P g m hk v τ b x a s) j).symm
  have he : i.val.2.val = n+1 := by omega
  have hq : beginAt (pin G D m) i.val.1 + i.val.2.val = q := i.property
  have hq' : beginAt (pin G D m) i.val.1 + (n+2) ≤ q+1 := by omega
  rw [left_end G P g m hk v _ i he,carrier,slotVal,dite_eq_right (by omega)]
  exact (state_tail G P g m hk v τ b x a i.val.1 hq').1

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.slot_view
#print axioms Erdos137.Relative.Multiplex.Gather.slot_start
#print axioms Erdos137.Relative.Multiplex.Gather.pass_carrier
#print axioms Erdos137.Relative.Multiplex.Gather.pull_carrier
