import UpTable
import PricePacket
import UpLine

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {X M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : good K M)
  (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {t : ℝ} (ht : (X:ℝ) ≤ t)

abbrev Label (J : Type) (X : ℕ) := Tag (Bool × Cell X) (J × Cell X)

def fee (t : ℝ) (V : Actual E) :=
  (packet hζ 1 t V).energy (Fintype.card Gal(E/ℚ)) (differentSum hζ)

theorem dot_fee (V : Actual E) : (Fintype.card Gal(E/ℚ):ℝ)*dot hζ t V V = fee hζ t V := by
  rw [fee,packet_split,dot,← div_div, mul_div_cancel₀]
  positivity

def reward (t : ℝ) (Z m : ℕ) (p : Label J X) :=
  (Z:ℝ)*(Z+1)*fee hζ t (blend (galSingle act) p.2) +
  ∑ z, (((Z:ℝ)+1)*m*p.1 z)*fee hζ t (actualUnit hζ hm h z)

include hm hg hu hx ht

theorem row_cost (Z : ℕ) (p : Label J X) :
    (table hζ hm hx h act (actualCore hζ act)).W p.1 (fun s => Z*p.2 s) t =
    dot hζ t (galRow hζ hm h act Z p) (galRow hζ hm h act Z p) := by
  rw [table_cost hζ hm hg hu hx h act ht]
  simp only [blend,Nat.cast_mul]
  rfl

theorem out_cost (p : Label J X) :
    (Fintype.card Gal(E/ℚ):ℝ)*(table hζ hm hx h act (actualCore hζ act)).W p.1 p.2 t =
      fee hζ t (galRow hζ hm h act 1 p) := by
  have he := row_cost hζ hm hg hu hx h act ht 1 p
  simp only [one_mul] at he
  rw [he,dot_fee]

theorem in_cost (Z m : ℕ) (p : Label J X) :
    (Fintype.card Gal(E/ℚ):ℝ)*(table hζ hm hx h act (actualCore hζ act)).dispersion Z m p.1 p.2 t =
      reward hζ hm h act t Z m p - fee hζ t (galRow hζ hm h act Z p) := by
  rw [Book.dispersion,row_cost hζ hm hg hu hx h act ht,mul_sub,dot_fee,mul_add,reward]
  congr 2
  · rw [mul_left_comm,← dot_fee,core_energy hζ (hx.trans ht) _ _ hx ht (single_fixed act)]
    rfl
  rw [Book.leafCost,mul_sum]
  exact sum_congr rfl fun z _ => by rw [unit_cost hζ hm hg hu hx h act ht,mul_left_comm,dot_fee]

end
end Erdos137.Up
#print axioms Erdos137.Up.out_cost
#print axioms Erdos137.Up.in_cost
