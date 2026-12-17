import UpRows

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {X M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : good K M)
  (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {t : ℝ} (ht : (X:ℝ) ≤ t)


def grab {α : Type} {n : ℕ} (xs : List α) (e : xs.length = n) (i : Fin n) : α :=
  xs.get ((finCongr e.symm) i)

theorem grab_sum {α : Type} {n : ℕ} (xs : List α) (e : xs.length = n) (f : α → ℝ) :
    (∑ i : Fin n, f (grab xs e i)) = ∑ i, f (xs.get i) :=
  (finCongr e.symm).sum_comp (fun i => f (xs.get i))

variable {U : Type} (T D : Orders J X U) (w k : ℕ)

def startTag := grab (incoming T D w k) (incoming_count T D w k)
def endTag := grab (outgoing T D w k) (outgoing_count T D w k)

def startRow (i : Fin (6*k+3)) := galRow hζ hm h act T.Z (startTag T D w k i)
def endRow (i : Fin (6*k+3)) := galRow hζ hm h act 1 (endTag T D w k i)

theorem line_mass (t : ℝ) :
    (∑ i, (packet hζ 1 t (startRow hζ hm h act T D w k i)).R) =
      lineMass hζ hm h act T D w k t := by
  rw [lineMass,sum_map]
  exact grab_sum _ (incoming_count T D w k) (fun p => mass t (galRow hζ hm h act T.Z p))

include hm hg hu hx ht in
theorem line_fee (hz : D.Z = T.Z) (m : ℕ) :
    (∑ i, (reward hζ hm h act t T.Z m (startTag T D w k i) -
      fee hζ t (startRow hζ hm h act T D w k i))) +
      (∑ i, fee hζ t (endRow hζ hm h act T D w k i)) =
    (Fintype.card Gal(E/ℚ):ℝ)*(table hζ hm hx h act (actualCore hζ act)).actual T D m w k t := by
  rw [← lineBill_eq _ _ _ hz,lineBill,mul_add,mul_sum,mul_sum]
  congr 1
  · refine (grab_sum _ (incoming_count T D w k) (fun p => reward hζ hm h act t T.Z m p -
        fee hζ t (galRow hζ hm h act T.Z p))).trans ?_
    exact sum_congr rfl fun i _ => (in_cost hζ hm hg hu hx h act ht T.Z m _).symm
  refine (grab_sum _ (outgoing_count T D w k) (fun p =>
      fee hζ t (galRow hζ hm h act 1 p))).trans ?_
  exact sum_congr rfl fun i _ => (out_cost hζ hm hg hu hx h act ht _).symm

end
end Erdos137.Up
#print axioms Erdos137.Up.line_fee
#print axioms Erdos137.Up.line_mass
