import UpMate

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsTotallyReal F] [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

variable (ho : M%2=1) (φ : E →+* ℂ)

theorem core_cluster_sum (r q : ℕ) (Q : Boards hζ hm hf hF Y Z) :
    let C := family hζ hm hf hF Y A hd
    (Core.graph (partner F φ) X).evaluate (C.joined (live hζ hm hf hF Y A hd Q r q w k t)) =
      ∑ i, ∑ l ∈ range (spanLines r (2*(r*q)) (Fintype.card (C.J i))),
        lineCore hm (reset (Q i) t) w k l (mate hζ hm hF ho φ i) := by
  intro C
  have hh (i : Clusters hζ) (b : Bool) (j : C.J i) :
      (C.slice i).label (mate hζ hm hF ho φ i b j) = spin (partner F φ) b ((C.slice i).label j) := rfl
  rw [evaluate_cluster C _ (mate hζ hm hF ho φ) hh]
  refine sum_congr rfl fun i _ => ?_
  let B := reset (Q i) t
  let N := spanLines r (2*(r*q)) (Fintype.card (C.J i))
  let P := mate hζ hm hF ho φ i
  let g (b : Bool) (j : Fiber hζ hF i) (l : ℕ) (s z : Cell X) :=
    (B.T l).netDot (B.D l) w k (.inl (j,s)) (.inl (P b j,z))
  have hin : C.finite i = (inferInstance : Fintype (Fiber hζ hF i)) := Subsingleton.elim _ _
  change (∑ b : Bool, @Finset.sum (C.J i) ℝ _ (@Finset.univ _ (C.finite i))
    (fun j => facet b (fun s z => ∑ l ∈ range N, g b j l s z))) =
    ∑ l ∈ range N, ∑ b : Bool, ∑ j : Fiber hζ hF i, facet b (g b j l)
  rw [hin]
  simp_rw [facet_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext b
    rw [sum_comm]
  rfl

include d hw ht ho in
theorem place_price (hx : 1 ≤ X) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, rowArch (conjAt φ) t (V a) (U a)) =
      (Core.graph (partner F φ) X).evaluate (C.joined (live hζ hm hf hF Y A hd Q r q w k t)) +
      outerPrice hζ hm hf hF Y A hd Q r q w k t φ := by
  intro C act n V U
  rw [core_cluster_sum w k t ho φ r q Q,outerPrice]
  rw [← sum_add_distrib]
  have H (i : Clusters hζ) (l : ℕ) :
      (∑ j, rowArch (conjAt φ) t
        (startRow hζ hm i.val (act i) ((reset (Q i) t).T l) ((reset (Q i) t).D l) w k j)
        (endRow hζ hm i.val (act i) ((reset (Q i) t).T l) ((reset (Q i) t).D l) w k j)) =
        lineCore hm (reset (Q i) t) w k l (mate hζ hm hF ho φ i) +
        AtCut.tailCost hζ hm (action hζ hF i) (reset (Q i) t) (other hζ hF φ i) w k l := by
    have hin : C.finite i = (inferInstance : Fintype (Fiber hζ hF i)) := Subsingleton.elim _ _
    have change_inst := congrArg (fun inst => @lineArch E _ _ _ X M Z _ _ hζ hm hf i.val
      (Fiber hζ hF i) inst (action hζ hF i) t (reset (Q i) t) w k l φ) hin
    exact change_inst.trans (cluster_line d w k hw t ht ho φ hx i l)
  let B (i : Clusters hζ) (l : ℕ) :=
    lineCore hm (reset (Q i) t) w k l (mate hζ hm hF ho φ i) +
      AtCut.tailCost hζ hm (action hζ hF i) (reset (Q i) t) (other hζ hF φ i) w k l
  refine (roster_sum C r n k (fun a => rowArch (conjAt φ) t (V a) (U a)) B (fun i l => H i l)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  exact sum_add_distrib

end
end Erdos137.Up
#print axioms Erdos137.Up.place_price
