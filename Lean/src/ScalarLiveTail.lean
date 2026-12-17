import ScalarCutRows
import ShiftTotal

/- The mixed contribution uses actual, cutoff row values, evaluated
at the automorphism and its partner, with the multiplicative kernel.
A minus sign changes the signed dot product to an edge cost. -/
namespace Erdos137.Scalar.Sink.AtCut
open Erdos137.Up Erdos137.Relative Erdos137.Shift.Band NumberField MeasureTheory Set Finset
open scoped Classical
noncomputable section

variable {X M Z : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j)) (hy : (X:ℝ) ≤ Y)
  (partner : Bool → J → Gal(E/ℚ))
  (htw : ∀ b j, (orbit hm hf a).side (if b then side j else !(side j)) =
    hζ.autToPow ℚ (partner b j))
  (w k l : ℕ) (hw : 2*Z ≤ k*w)
  (ht : (Q.T l).tag = fun s => (side s.1,s.2))
  (hd : (Q.D l).tag = fun s => (side s.1,s.2))

def sectionCost (j : J) (b : Bool) (u : ℝ) :=
  inner b (fun v => -signed hζ hm act Q w k l (act j) (partner b j) u v) X u

def tailCost :=
  ∑ j, ∑ c : Cell X, ∑ b : Bool,
    ∫ u in left c..right c, sectionCost hζ hm act Q partner w k l j b u

include hi ho hy htw hw ht hd in
theorem mixed_eq (j : J) (s : Cell X) (b : Bool) {u v : ℝ}
    (hu : 0 < u) (hs : inside s u) (hv : (X:ℝ) < v) :
    -signed hζ hm act Q w k l (act j) (partner b j) u v =
      (Q.T l).crossCharge (Q.D l) w k
        ((j,s),(orbit hm hf a).side (if b then side j else !(side j)),v) := by
  have he : matchesSlot act (act j) u (j,s) := ⟨rfl,hs⟩
  have hp := (Nat.cast_nonneg X).trans_lt hv
  rw [signed_eq hζ hm act side hi ho hy Q w k l _ _ hu hp ht hd,
    slot_here act hi _ hu he,beyond hζ act _ hp hv.le,
    Request.netDot_mixed _ _ _ _ (by rw [Q.ht]; exact hw) (by rw [Q.hd]; exact hw),
    neg_neg,htw]

include hi ho hy htw hw ht hd in
theorem section_eq (j : J) (s : Cell X) (b : Bool) {u : ℝ}
    (hu : 0 < u) (hs : inside s u) :
    sectionCost hζ hm act Q partner w k l j b u =
      inner b (fun v => (Q.T l).crossCharge (Q.D l) w k
        ((j,s),(orbit hm hf a).side (if b then side j else !(side j)),v)) X u := by
  unfold sectionCost inner
  refine congrArg (u⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  dsimp only [load]
  rw [mixed_eq hζ hm act Q side hi ho hy partner htw w k l hw ht hd j s b hu hs hv]

include hi ho hy htw hw ht hd in
theorem tail_eq :
    tailCost hζ hm act Q partner w k l =
      pairCost (orbit hm hf a) (Q.T l) (Q.D l) w k side := by
  unfold tailCost pairCost
  refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  have he := bounds c
  rw [intervalIntegral.integral_of_le he.2.1,intervalIntegral.integral_of_le he.2.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (μ:=volume) (s:=Set.Ioc (left c) (right c))
      (volume.ae_ne (right c))] with u hu hn
  have hu' := (zero_lt_one.trans_le he.1).trans hu.1
  exact section_eq hζ hm act Q side hi ho hy partner htw w k l hw ht hd j c b hu'
    ((inside_range c hu').mpr ⟨hu.1.le,lt_of_le_of_ne hu.2 hn⟩)

end
end Erdos137.Scalar.Sink.AtCut
