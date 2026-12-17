import UpList

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField
open scoped Classical
noncomputable section
variable {S J U : Type}

theorem sum_map (xs : List S) (f : S → ℝ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact (Fin.sum_univ_succ (fun i : Fin (xs.length+1) => f ((x::xs).get i))).symm

variable {X M Z : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (h : (ZMod M)ˣ) [Fintype J] (act : J → Gal(E/ℚ)) (side : J → Bool)

abbrev Orders (J : Type) (X : ℕ) (U : Type) := Request (J × Cell X) (Bool × Cell X) U

def lineMass (T D : Orders J X U) (w k : ℕ) (Y : ℝ) :=
  ((incoming T D w k).map (fun p => mass Y (galRow hζ hm h act T.Z p))).sum

theorem lineMass_le (hi : Function.Injective act)
    (ho : ∀ j, (orbit hm hf h).side (side j) = hζ.autToPow ℚ (act j))
    (T D : Orders J X U) (hz : D.Z = T.Z)
    (w k : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    lineMass hζ hm h act T D w k Y ≤
      (6*(k:ℝ)+3)*((Fintype.card Gal(E/ℚ):ℝ)*(ceiling X*T.Z)) := by
  rw [lineMass,sum_map]
  refine (sum_le_sum (fun i _ => mass_le hζ hm hf h act side hi ho _
    (incoming_valid T D w k hz _ (List.get_mem _ i)) hy)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,incoming_count,nsmul_eq_mul]
  push_cast
  rfl

def lineBill (P : Account J X) (T D : Orders J X U) (w k m : ℕ) (Y : ℝ) :=
  (∑ i : Fin (incoming T D w k).length,
    let p := (incoming T D w k).get i
    P.dispersion T.Z m p.1 p.2 Y) +
  ∑ i : Fin (outgoing T D w k).length,
    let p := (outgoing T D w k).get i
    P.W p.1 p.2 Y

theorem lineBill_eq (P : Account J X) (T D : Orders J X U) (hz : D.Z = T.Z)
    (w k m : ℕ) (Y : ℝ) : lineBill P T D w k m Y = P.actual T D m w k Y := by
  rw [actual_eq T D w k P m hz,Book.packets,Book.rows,sum_map,sum_map]
  rfl

end
end Erdos137.Up
#print axioms Erdos137.Up.lineMass_le
#print axioms Erdos137.Up.lineBill_eq
