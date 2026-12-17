import ScalarFlowView
import ScalarLiveTail
import ShiftClusters

/- The reflected physical edge starts at the actual conjugate label
for each embedding. Its total is consequently independent of that
embedding, even when the conjugating element itself is not. -/
namespace Erdos137.Scalar.Sink.Cyclotomic
open Erdos137.Relative Erdos137.Shift.Band NumberField Module Finset
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r w : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] [IsTotallyReal F] (hF : finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)
  (Q : Boards hζ hm hx hF Y Z)

def other (φ : E →+* ℂ) (m : Clusters hζ) (b : Bool) (j : Fiber hζ hF m) :=
  let c := (selected_conjugation F φ).exists.choose
  if b then action hζ hF m j else c.restrictScalars ℚ * action hζ hF m j

theorem other_side (ho : M%2=1) (φ : E →+* ℂ) (m : Clusters hζ) (b : Bool) (j : Fiber hζ hF m) :
    let a := (family hζ hm hx hF Y A hd).slice m |>.side j
    (orbit hm hx m.val).side (if b then a else !a) =
      hζ.autToPow ℚ (other hζ hF φ m b j) := by
  intro a
  cases b
  · let c := (selected_conjugation F φ).exists.choose.restrictScalars ℚ
    have hc : ComplexEmbedding.IsConj φ c := (selected_conjugation F φ).exists.choose_spec
    obtain ⟨he,hs⟩ := owner_conj hζ hm.one_lt ho hc (action hζ hF m j)
    have hn : side hζ (c * action hζ hF m j) = !a := by
      change side hζ (c * action hζ hF m j) = !(side hζ (action hζ hF m j))
      revert hs
      cases side hζ (action hζ hF m j) <;> cases side hζ (c * action hζ hF m j) <;> decide
    have H := orientation_at hζ hm hx (he.trans j.property)
    rw [hn] at H
    exact H
  · exact orient_action hζ hm hx hF Y A hd m j

def outerPrice (r w v k : ℕ) (t : ℝ) (φ : E →+* ℂ) :=
  let C := family hζ hm hx hF Y A hd
  ∑ m, ∑ l ∈ range (spanLines r (2*(r*w)) (Fintype.card (C.J m))),
    AtCut.tailCost hζ hm (action hζ hF m) (reset (Q m) t) (other hζ hF φ m) v k l

def physicalPrice (r w v k : ℕ) (t : ℝ) :=
  let C := family hζ hm hx hF Y A hd
  average C (live hζ hm hx hF Y A hd Q r w v k t) +
    (∑ φ : InfinitePlace E, (φ.mult:ℝ)*outerPrice hζ hm hx hF Y A hd Q r w v k t φ.embedding) /
      finrank ℚ E

variable {hζ hm hx hF Y A hd Q} {p : (family hζ hm hx hF Y A hd).Table}
  (h : Display hζ hm hx hF Y A hd r w True p Q)

set_option maxHeartbeats 1200000
include h in
theorem Display.outer_eq (ho : M%2=1) (v k : ℕ) (hv : 2*Z ≤ k*v) (t : ℝ) (ht : (X:ℝ) ≤ t)
    (φ : E →+* ℂ) :
    outerPrice hζ hm hx hF Y A hd Q r w v k t φ =
      edgeTotal (family hζ hm hx hF Y A hd) (systems hζ hm hx) Q r (2*(r*w)) v k t := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
  have hh := AtCut.tail_eq hζ hm (action hζ hF m) (reset (Q m) t) _
    (injective_action hζ hF m) (orient_action hζ hm hx hF Y A hd m)
    ht _ (other_side hζ hm hx hF Y A hd ho φ m) v k l hv (h.tags m t l).1 (h.tags m t l).2
  refine hh.trans ?_
  have hf : (inferInstance : Fintype (Fiber hζ hF m)) = (family hζ hm hx hF Y A hd).finite m :=
    Subsingleton.elim _ _
  exact congrArg (fun inst => @pairCost X M (Fiber hζ hF m) (ZMod M)ˣ inst
    (orbit hm hx m.val) ((reset (Q m) t).T l) ((reset (Q m) t).D l) v k
      ((family hζ hm hx hF Y A hd).slice m).side) hf

include h in
theorem Display.physical_eq (ho : M%2=1) (v k : ℕ) (hv : 2*Z ≤ k*v) (t : ℝ) (ht : (X:ℝ) ≤ t) :
    let C := family hζ hm hx hF Y A hd
    physicalPrice hζ hm hx hF Y A hd Q r w v k t =
      average C p + edgeTotal C (systems hζ hm hx) Q r (2*(r*w)) v k t := by
  intro C
  dsimp only [physicalPrice]
  simp_rw [h.live_average ho v k hv t,h.outer_eq ho v k hv t ht]
  rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,mul_div_cancel_left₀]
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'

end
end Erdos137.Scalar.Sink.Cyclotomic
