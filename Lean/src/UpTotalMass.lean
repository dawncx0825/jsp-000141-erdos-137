import UpLine

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField
open scoped Classical
noncomputable section
variable {I G K : Type} [Field K] [Fintype I] {X M Z : ℕ}
  {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (C : Family G K I X) (h : I → (ZMod M)ˣ)
  (act : ∀ i, C.J i → Gal(E/ℚ)) {Y : ℝ}
  (Q : ∀ i, Lines (C.J i) (orbit hm hf (h i)) Y Z)

def packetMass (r n w k : ℕ) (t : ℝ) :=
  ∑ i, ∑ l ∈ range (spanLines r n (Fintype.card (C.J i))),
    lineMass hζ hm (h i) (act i) ((reset (Q i) t).T l) ((reset (Q i) t).D l) w k t

def slope (r k : ℕ) :=
  ∑ i, (1+r*(2*Fintype.card (C.J i)):ℕ) * ((6*(k:ℝ)+3)*(ceiling X*32))

theorem slope_pos (r k : ℕ) : 0 ≤ slope C r k := by
  unfold slope
  exact sum_nonneg fun i _ => by positivity

theorem packetMass_le (hi : ∀ i, Function.Injective (act i))
    (ho : ∀ i j, (orbit hm hf (h i)).side ((C.slice i).side j) = hζ.autToPow ℚ (act i j))
    (r n w k : ℕ) (hz : (Z:ℝ) ≤ 32*n) {t : ℝ} (ht : 1 ≤ t) :
    packetMass hζ hm hf C h act Q r n w k t ≤
      Fintype.card Gal(E/ℚ) * (slope C r k * (n+1:ℝ)*n) := by
  unfold packetMass slope
  simp only [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let A := reset (Q i) t
  have he (l : ℕ) := lineMass_le hζ hm hf (h i) (act i) (C.slice i).side
    (hi i) (ho i) (A.T l) (A.D l) ((A.hd l).trans (A.ht l).symm) w k ht
  simp_rw [A.ht] at he
  refine (sum_le_sum fun l _ => he l).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,spanLines,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ((1+r*(2*Fintype.card (C.J i)):ℕ):ℝ) * ((n:ℝ)+1) *
        ((6*(k:ℝ)+3)*((Fintype.card Gal(E/ℚ):ℝ)*(ceiling X*(32*(n:ℝ))))) := by
          push_cast
          gcongr
    _ = _ := by push_cast; ring

end
end Erdos137.Up
#print axioms Erdos137.Up.packetMass_le
