import PricePacket
import TraceProfile
import ShiftBernStair

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative Erdos364.Stability
open scoped Classical ArithmeticFunction
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)

def traceTest (m : ℕ) : JumpTest :=
  (JumpTest.stairs (show (0:ℝ) < 1 from one_pos) (le_refl 0) zero_lt_one m).plus
    (JumpTest.stairs (show (0:ℝ) < 1/9 by norm_num) (le_refl 0) zero_lt_one (-9*m))

def traceRow (m : ℕ) : Actual E := fun _ => traceTest m

theorem traceTest_eval (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (traceTest m).eval u = m * (Trace.carry u:ℝ) := by
  rw [traceTest,JumpTest.plus_eval,JumpTest.stairs_eval _ _ _ _ hu,
    JumpTest.stairs_eval _ _ _ _ hu,one_mul,add_zero,add_zero,one_div,inv_mul_eq_div,Trace.carry_eq,
    ← Int.natCast_floor_eq_floor hu,← Int.natCast_floor_eq_floor (by positivity : 0 ≤ u/9),
    Int.cast_natCast,Int.cast_natCast]
  ring

theorem localEdge_const (a X : ℝ) (J : JumpTest) (n : ℕ) (v : FinitePlace E) :
    localEdge a X (fun _ => J) (fun _ => J) n v =
      Fintype.card Gal(E/ℚ) * contact a X J.eval J.eval n := by
  simp only [localEdge,oriented,inertia_const]
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem directed_const (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (a X : ℝ) (J : JumpTest) :
    galDirected a X (E:=E) (fun _ => J) (fun _ => J) =
    Fintype.card Gal(E/ℚ) * ∑ n ∈ nset a X, Λ n * contact a X J.eval J.eval n := by
  rw [galDirected,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : Λ n = 0
  · simp [hn]
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  simp only [galEdge,hp.pow_minFac hk.ne',localEdge_const,← sum_mul,mass_above E hp,one_mul]
  ring

variable {X : ℕ} (hx : 1 ≤ X)
include hx

theorem trace_contact (m : ℕ) :
    (∑ n ∈ nset 1 X, Λ n * contact 1 X (traceTest m).eval (traceTest m).eval n) =
      m^2 * (Trace.profile X).C := by
  have ht : (1:ℝ) ≤ X := by exact_mod_cast hx
  have h := Eval.sum (nset 1 X) fun n _ =>
    (down_eval (traceTest m) (traceTest m) n one_pos ht).mul (Λ n)
  rw [← h.val]
  change _ = (m:ℝ)^2 * ∫ u in (1:ℝ)..X, Trace.contact X u
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  intro u hu
  have hp := zero_le_one.trans hu.1
  have he : range (X+1) = insert 0 (nset 1 X) := by
    ext n
    simp [nset]
  dsimp only
  rw [Trace.contact,he,sum_insert (show 0 ∉ nset 1 X by simp [nset]),
    show Λ 0 = 0 by simp,zero_mul,zero_add,mul_sum,sum_div,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [down,traceTest_eval m hp,traceTest_eval m (by positivity : 0 ≤ u/n)]
  ring

theorem trace_square (E : Type) [Field E] [NumberField E] (m : ℕ) :
    square 1 X (traceRow (E:=E) m) = Fintype.card Gal(E/ℚ) * (m^2 * (Trace.profile X).Q) := by
  unfold square traceRow
  rw [sum_const,card_univ,nsmul_eq_mul]
  congr 1
  change _ = (m:ℝ)^2 * ∫ u in (1:ℝ)..X, (Trace.carry u:ℝ)^2/u^2
  rw [contact,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by exact_mod_cast hx : (1:ℝ) ≤ X)]
  intro u hu
  dsimp only
  rw [Nat.cast_one,div_one,traceTest_eval m (zero_le_one.trans hu.1)]
  ring

theorem trace_packet (m : ℕ) :
    (packet hζ 1 X (traceRow m)).C =
      Fintype.card Gal(E/ℚ) * (m^2 * (Trace.profile X).C +
        differentSum hζ / 2 * (m^2 * (Trace.profile X).Q)) := by
  have h := trace_square hx E m
  unfold traceRow at *
  rw [packet_const,directed_const,trace_contact hx,h]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.trace_packet
