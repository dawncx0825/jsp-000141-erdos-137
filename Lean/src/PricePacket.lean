import PriceExpand
import ScalarPacket

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)

def square (a X : ℝ) (S : Actual E) := ∑ g, contact a X (S g).eval (S g).eval 1

def inertiaFee (v : FinitePlace E) (σ : inertia (place v).asIdeal) :=
  (multiplicity (place v).asIdeal (Ideal.span
    {σ.val • localParam hζ v - localParam hζ v}):ℝ) * log (prime v) /
      (Nat.card (inertia (place v).asIdeal):ℝ)

def deltaAt (v : FinitePlace E) := ∑ σ : inertia (place v).asIdeal, inertiaFee hζ v σ

def differentSum := ∑ v ∈ ramSet E M, measure v * deltaAt hζ v

def localSame (a X : ℝ) (S : Actual E) (v : FinitePlace E) :=
  (∑ g, ∑ σ : inertia (place v).asIdeal, inertiaFee hζ v σ *
    contact a X (S g).eval (S (σ.val*g)).eval 1) / 2

def galSame (a X : ℝ) (S : Actual E) :=
  ∑ v ∈ ramSet E M, measure v * localSame hζ a X S v

def packet (a X : ℝ) (S : Actual E) : Scalar.Profile where
  A := meanArch a X S S / 2
  B := galLog a X S
  R := galRank a X S
  Q := square a X S
  C := galDirected a X S S + galSame hζ a X S

theorem localDiag_split (a X : ℝ) (S : Actual E) (v : FinitePlace E) :
    localDiag hζ a X S S v = deltaAt hζ v * square a X S - 2 * localSame hζ a X S v := by
  unfold localDiag localSame square deltaAt equal
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum,sum_div,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  unfold inertiaFee
  ring

theorem galDiag_split (a X : ℝ) (S : Actual E) :
    galDiag hζ a X S S = differentSum hζ * square a X S - 2 * galSame hζ a X S := by
  simp only [galDiag,localDiag_split,differentSum,galSame,sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by ring

theorem packet_split (a X : ℝ) (S : Actual E) :
    (packet hζ a X S).energy (Fintype.card Gal(E/ℚ)) (differentSum hζ) =
      actual hζ a X S S / 2 := by
  rw [actual,galDiag_split]
  unfold Scalar.Profile.energy packet galMoments
  dsimp only
  ring

theorem localDiag_const (a X : ℝ) (J : JumpTest) (v : FinitePlace E) :
    localDiag hζ a X (fun _ => J) (fun _ => J) v = 0 := by
  simp [localDiag,equal]

theorem localSame_const (a X : ℝ) (J : JumpTest) (v : FinitePlace E) :
    localSame hζ a X (fun _ => J) v =
      deltaAt hζ v / 2 * square a X (E:=E) (fun _ => J) := by
  linarith only [localDiag_const hζ a X J v,localDiag_split hζ a X (fun _ => J) v]

theorem packet_const (a X : ℝ) (J : JumpTest) :
    (packet hζ a X (fun _ => J)).C =
    galDirected a X (E:=E) (fun _ => J) (fun _ => J) +
      differentSum hζ / 2 * square a X (E:=E) (fun _ => J) := by
  simp only [packet,galSame,localSame_const,differentSum,sum_div,sum_mul]
  congr 1
  exact sum_congr rfl fun v _ => by ring

end
end Erdos137.Price
#print axioms Erdos137.Price.packet_split
#print axioms Erdos137.Price.packet_const
