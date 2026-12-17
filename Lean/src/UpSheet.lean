import UpRoster
import UpPhysical

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price
open scoped Classical
noncomputable section

structure Sheet (I : Type) where
  p : I → Profile
  f : I → Profile
  leaf : I → ℝ

namespace Sheet
variable {I : Type} [Fintype I] (S : Sheet I)

def net (e D : ℝ) :=
  (∑ i, (S.leaf i - (S.p i).energy e D)) + ∑ i, (S.f i).energy e D

def ranks := ∑ i, (S.p i).R

theorem error_le (e D price Λ target slack frame leading : ℝ)
    (hp : price + S.net e D + Real.log Λ * S.ranks ≤ target + slack)
    (hf : (∑ i, (S.p i).A) - (∑ i, (S.f i).A) + (frame-leading) ≤ price) :
    errors e D S.p S.f S.leaf target (frame + Real.log Λ * S.ranks) leading ≤ slack := by
  unfold net at hp
  unfold errors
  linarith only [hp,hf]
end Sheet

variable {I G L : Type} [Field L] [Fintype I] {X M Z : ℕ}
  {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : good K M)
  (hx : 1 ≤ (X:ℝ)) (hf : (X:ℝ) < M-1)
  (C : Family G L I X) (h : I → (ZMod M)ˣ)
  (act : ∀ i, C.J i → Gal(E/ℚ)) {Y : ℝ}
  (Q : ∀ i, Lines (C.J i) (orbit hm hf (h i)) Y Z)
  (r n w k : ℕ) (t : ℝ) (m : ℕ)

def sheet : Sheet (Roster C r n k) where
  p a := packet hζ 1 t (entry hζ hm hf C h act Q r n w k t a)
  f a := packet hζ 1 t (exitRow hζ hm hf C h act Q r n w k t a)
  leaf := share hζ hm hf C h act Q r n w k t m

theorem sheet_ranks :
    (sheet hζ hm hf C h act Q r n w k t m).ranks =
    packetMass hζ hm hf C h act Q r n w k t :=
  roster_mass hζ hm hf C h act Q r n w k t

include hg hu in
theorem sheet_net (ht : (X:ℝ) ≤ t) :
    (sheet hζ hm hf C h act Q r n w k t m).net (finrank ℚ E) (differentSum hζ) =
    (finrank ℚ E:ℝ)*lineTotal C (fun i => orbit hm hf (h i))
      (fixedTable hζ hm hx C h act) Q r n m w k t := by
  have hcard : Fintype.card Gal(E/ℚ) = finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  exact (show (sheet hζ hm hf C h act Q r n w k t m).net (finrank ℚ E) (differentSum hζ) =
      (sheet hζ hm hf C h act Q r n w k t m).net (Fintype.card Gal(E/ℚ)) (differentSum hζ)
      by rw [hcard]).trans (roster_fee hζ hm hg hu hx hf C h act Q r n w k t ht m)

end
end Erdos137.Up
#print axioms Erdos137.Up.sheet_net
#print axioms Erdos137.Up.Sheet.error_le
