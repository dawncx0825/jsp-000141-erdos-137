import UpChebPriceArchive
import PriceWarmSum
import UpAverageFee
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}
open scoped BigOperators

def historyRate (j : MarkIndex B.J I X Z) (ε : ℝ) :=
  ((packet hζ 1 t (cells hζ V fee D j)).R / Fintype.card Gal(E/ℚ) - ε) / Up.factor j

theorem old_total :
    oldRate hζ V fee D B.pastMean * B.scale =
      ∑ j : MarkIndex B.J I X Z, B.ω₀ * (batch G * B.old j.1 j.2.2) *
        historyRate B hζ V fee D j 0 := by
  rw [Signals.scale,oldRate,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => ∑ l,
    B.ω₀ * (batch G * B.old j l) * historyRate B hζ V fee D (j,i,l) 0)]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [historyRate,Up.factor,cells,sub_zero,Signals.pastMean,expect_eq_sum_div_card,
    card_univ,← sum_mul,← mul_sum]
  have hp : (Fintype.card B.J:ℝ) ≠ 0 := by positivity
  field_simp

variable {B} {ι : Type} (o : Finset ι) (x : ↥o → Historic B)
def historyWidth (j : MarkIndex B.J I X Z) :=
  ∑ i : ↥o, if (x i).j = j then (x i).d.len else 0

theorem old_grouped (ε : ℝ) :
    oldYield hζ V fee D o x ε =
      ∑ j : MarkIndex B.J I X Z, B.ω j * historyWidth o x j *
        historyRate B hζ V fee D j ε := by
  unfold historyWidth oldYield
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j (i : ↥o) =>
    B.ω j * (if (x i).j = j then (x i).d.len else 0) * historyRate B hζ V fee D j ε)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,ite_eq_left (mem_univ _),
    historyRate,Historic.profit]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.old_grouped
#print axioms Erdos137.Price.old_total
