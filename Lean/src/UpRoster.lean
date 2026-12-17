import UpLineFee
import UpTotalMass

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {I G L : Type} [Field L] [Fintype I] {X M Z : ℕ}
  {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : good K M)
  (hx : 1 ≤ (X:ℝ)) (hf : (X:ℝ) < M-1)
  (C : Family G L I X) (h : I → (ZMod M)ˣ)
  (act : ∀ i, C.J i → Gal(E/ℚ)) {Y : ℝ}
  (Q : ∀ i, Lines (C.J i) (orbit hm hf (h i)) Y Z)
  (r n w k : ℕ) (t : ℝ)

abbrev Roster := Σ i, Fin (spanLines r n (Fintype.card (C.J i))) × Fin (6*k+3)

theorem roster_sum (f : Roster C r n k → ℝ) (g : I → ℕ → ℝ)
    (H : ∀ i (l : Fin (spanLines r n (Fintype.card (C.J i)))),
      ∑ j, f ⟨i,l,j⟩ = g i l) :
    ∑ a, f a = ∑ i, ∑ l ∈ range (spanLines r n (Fintype.card (C.J i))), g i l := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun l _ => H i l

def entry (a : Roster C r n k) :=
  let B := reset (Q a.1) t
  startRow hζ hm (h a.1) (act a.1) (B.T a.2.1) (B.D a.2.1) w k a.2.2

def exitRow (a : Roster C r n k) :=
  let B := reset (Q a.1) t
  endRow hζ hm (h a.1) (act a.1) (B.T a.2.1) (B.D a.2.1) w k a.2.2

def share (m : ℕ) (a : Roster C r n k) :=
  let B := reset (Q a.1) t
  reward hζ hm (h a.1) (act a.1) t (B.T a.2.1).Z m
    (startTag (B.T a.2.1) (B.D a.2.1) w k a.2.2)

def fixedTable (i : I) : Account (C.J i) X :=
  table hζ hm hx (h i) (act i) (actualCore hζ (act i))

theorem roster_mass :
    (∑ a, (packet hζ 1 t (entry hζ hm hf C h act Q r n w k t a)).R) =
    packetMass hζ hm hf C h act Q r n w k t :=
  roster_sum C r n k _ _ (fun i l => line_mass hζ hm (h i) (act i)
    ((reset (Q i) t).T l) ((reset (Q i) t).D l) w k t)

include hg hu in
theorem roster_fee (ht : (X:ℝ) ≤ t) (m : ℕ) :
    (∑ a, (share hζ hm hf C h act Q r n w k t m a -
      fee hζ t (entry hζ hm hf C h act Q r n w k t a))) +
      (∑ a, fee hζ t (exitRow hζ hm hf C h act Q r n w k t a)) =
    (Module.finrank ℚ E:ℝ)*lineTotal C (fun i => orbit hm hf (h i))
      (fixedTable hζ hm hx C h act) Q r n m w k t := by
  rw [← IsGalois.card_aut_eq_finrank ℚ E,Nat.card_eq_fintype_card,
    ← sum_add_distrib,lineTotal,mul_sum]
  simp_rw [mul_sum]
  refine roster_sum C r n k _ _ (fun i l => ?_)
  rw [sum_add_distrib]
  let B := reset (Q i) t
  exact line_fee hζ hm hg hu hx (h i) (act i) ht (B.T l) (B.D l) w k
    ((B.hd l).trans (B.ht l).symm) m

end
end Erdos137.Up
#print axioms Erdos137.Up.roster_fee
#print axioms Erdos137.Up.roster_mass
