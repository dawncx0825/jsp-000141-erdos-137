import GeomLiveDiagonal

/- On a common occupied sheet the product of the two adjacent
   changes of basis is exactly the node transmission. Its inverse
   on the local letter gives the original letter before perturbation. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open Joint.Endpoint.Split
open scoped Classical

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

abbrev fMarked {I J : Type} [Fintype J] [DecidableEq J] [Fintype I]
    (c : I ↪ J) (n : ℕ) : Fintype (Clock.Selected c n) := inferInstance

abbrev fChosen (G : Joint.Plan E A) {D : Type} [Fintype D] [DecidableEq D] (m : Mark G)
    {n : ℕ} : Fintype (Clock.Selected (pin G D m) n) :=
  fMarked (pin G D m) n

attribute [local instance 1500] fChosen

abbrev pieceSplit :=
  (G.group m.1).J.split v.embedding hk ((G.group m.1).spacing_pos hk)

abbrev entry (n q : ℕ) := Clock.first (pin G D m) n q
abbrev exitAt (n q : ℕ) := second (pin G D m) n q

variable (s : ↥(Clock.slice (D ⊕ G.Col) n q))

set_option maxHeartbeats 400000 in
theorem left_view (x : Vec (Edge G (D := D) m n q)) :
    Layer.view (entry G (D := D) m n q) (run (leftMat G P g m hk v n q) x) s =
      ((amplitude G P g m κ s.val : ℂ)⁻¹) •
        run (embed (pieceSplit G m hk v).L) (Layer.view (entry G (D := D) m n q) x s) := by
  have he : Layer.view (entry G (D := D) m n q) (run (leftMat G P g m hk v n q) x) s =
      Layer.view (entry G (D := D) m n q) (run (Clock.input (G.group m.1).J (pin G D m)
        v.embedding hk ((G.group m.1).spacing_pos hk) (amplitude G P g m κ) q) x) s := by
    funext i
    simp only [Layer.view,run_act,Hermite.act]
    refine sum_congr rfl fun j _ => ?_
    rw [leftMat]
    split
    · rename_i h
      subst j
      unfold entry
      erw [Clock.input,Layer.block_diag,left_diag G P g m hk v s i,Complex.ofReal_div]
    rfl
  rw [he,Clock.input]
  unfold entry
  erw [Layer.block_view]
  funext i
  simp only [run_act,Hermite.act,Pi.smul_apply,smul_eq_mul,embed,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold pieceSplit; ring

set_option maxHeartbeats 400000 in
theorem right_view (x : Vec (Edge G (D := D) m n (q+1))) :
    Layer.view (exitAt G (D := D) m n q) (run (rightMat G P g m hk v n (q+1)) x) s =
      (amplitude G P g m κ s.val : ℂ) •
        run (embed (pieceSplit G m hk v).U) (Layer.view (exitAt G (D := D) m n q) x s) := by
  have he : Layer.view (exitAt G (D := D) m n q) (run (rightMat G P g m hk v n (q+1)) x) s =
      Layer.view (exitAt G (D := D) m n q) (run (Clock.output (G.group m.1).J (pin G D m)
        v.embedding hk ((G.group m.1).spacing_pos hk) (amplitude G P g m κ) (q+1)) x) s := by
    funext i
    simp only [Layer.view,run_act,Hermite.act]
    refine sum_congr rfl fun j _ => ?_
    rw [rightMat]
    split
    · rename_i h
      subst j
      unfold exitAt
      erw [Clock.output,Layer.block_diag,right_diag G P g m hk v s i,Complex.ofReal_mul]
    rfl
  rw [he,Clock.output]
  unfold exitAt
  erw [Layer.block_view]
  funext i
  simp only [run_act,Hermite.act,Pi.smul_apply,smul_eq_mul,embed,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold pieceSplit; ring

theorem pass (x : Vec (Edge G (D := D) m n q))
    (y : Vec (Edge G (D := D) m n (q+1)))
    (h : Layer.view (entry G (D := D) m n q) x s =
      Layer.view (exitAt G (D := D) m n q) (run (rightMat G P g m hk v n (q+1)) y) s) :
    Layer.view (entry G (D := D) m n q) (run (leftMat G P g m hk v n q) x) s =
      run (pieceSplit G m hk v).node.T (Layer.view (exitAt G (D := D) m n q) y s) := by
  rw [left_view,h,right_view,map_smul,inv_smul_smul₀
    (Complex.ofReal_ne_zero.mpr (amp_pos G P g m hk s.val).ne'),← act_mul]
  rfl

theorem recover (x : Vec (Edge G (D := D) m n (q+1))) (a : Vec (Fin (G.group m.1).J.N))
    (h : Layer.view (exitAt G (D := D) m n q) x s =
      ((amplitude G P g m κ s.val : ℂ)⁻¹) • run (embed (pieceSplit G m hk v).V) a) :
    Layer.view (exitAt G (D := D) m n q) (run (rightMat G P g m hk v n (q+1)) x) s = a := by
  rw [right_view,h,map_smul,smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr (amp_pos G P g m hk s.val).ne'),← act_mul,UV,act_one]

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.pass
#print axioms Erdos137.Relative.Multiplex.Gather.recover
