import GeomSweepIdle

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

private theorem row_away {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (e : S × I ↪ J) {j : J} (hj : j ∉ Set.range e) : j ∈ Layer.idle e := by
  refine mem_compl.mpr fun h => ?_
  obtain ⟨k,_,hk⟩ := mem_image.mp h
  exact hj ⟨k,hk⟩

private theorem away_block {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (e : S × I ↪ J) {j k : J} (h : j ≠ k) (hj : j ∉ Set.range e) (M : S → Mat I) (d : ℂ) :
    Layer.block e M d j k = 0 := by
  rw [Layer.block_idle _ _ _ (row_away e hj),ite_eq_right h]


section
attribute [local instance 1500] fChosen

private theorem left_away {i j : Edge G (D := D) m n q} (hi : i.val.2.val = n+1) (hj : i ≠ j) :
    leftMat G P g m hk v n q i j = 0 := by
  rw [leftMat,ite_eq_right hj,Clock.input]
  exact away_block (entry G (D := D) m n q) hj
    (fun h => by have := (first_iff (pin G D m) i).mp h; omega) _ _

private theorem right_away {i j : Edge G (D := D) m n q} (hi : i.val.2.val = 0) (hj : i ≠ j) :
    rightMat G P g m hk v n q i j = 0 := by
  rw [rightMat,ite_eq_right hj]
  cases q with
  | zero => simp only [Clock.output,ite_eq_right hj]
  | succ q =>
    rw [Clock.output]
    exact away_block (exitAt G (D := D) m n q) hj
      (fun h => by have := (second_iff (pin G D m) i).mp h; omega) _ _
end

theorem left_end (y : Vec (Edge G (D := D) m n q)) (i : Edge G (D := D) m n q)
    (hi : i.val.2.val = n+1) :
    run (leftMat G P g m hk v n q) y i = (tipScale G P g m i.val.1 : ℂ) * y i := by
  rw [run_act,Hermite.act,sum_eq_single i]
  · have he : i.val.2 = Fin.last (n+1) := Fin.ext hi
    rw [leftMat,ite_eq_left rfl,leftScale,he,Clock.low,Fin.lastCases_last,
      ← Real.log_sqrt (tip_pos G P g m i.val.1).le,
      Real.exp_log (Real.sqrt_pos.mpr (tip_pos G P g m i.val.1))]
    rfl
  · intro j _ hj
    rw [left_away G P g m hk v hi hj.symm,zero_mul]
  simp

theorem right_start (y : Vec (Edge G (D := D) m n q)) (i : Edge G (D := D) m n q)
    (hi : i.val.2.val = 0) :
    run (rightMat G P g m hk v n q) y i = y i := by
  rw [run_act,Hermite.act,sum_eq_single i]
  · have he : i.val.2 = 0 := Fin.ext hi
    rw [rightMat,ite_eq_left rfl,rightScale,he,high,Fin.cases_zero,
      Real.exp_zero,Complex.ofReal_one,one_mul]
  · intro j _ hj
    rw [right_away G P g m hk v hi hj.symm,zero_mul]
  simp

omit [Fintype X] in
theorem transfer_start (y : Vec (Edge G (D := D) m n q)) (i : Edge G (D := D) m n q)
    (hi : i.val.2.val = 0) :
    run (liveNode G (D := D) m hk v n q).T y i = y i := by
  cases q with
  | zero =>
    rw [liveNode,identityNode,Layer.node]
    refine (Layer.block_apply_idle _ _ _ _ ?_).trans (one_mul _)
    simp [Layer.idle]
  | succ q =>
    rw [liveNode,Layer.node]
    refine (Layer.block_apply_idle _ _ _ _ ?_).trans (one_mul _)
    exact row_away _ (fun h => (not_lt_of_ge hi.le) ((second_iff (pin G D m) i).mp h))

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.left_end
#print axioms Erdos137.Relative.Multiplex.Gather.right_start
#print axioms Erdos137.Relative.Multiplex.Gather.transfer_start
