import UpNet
import ScalarLiveTail

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory
open scoped Classical
noncomputable section

def archK (b : Bool) := if b then sameEnd else oppEnd
def Kd (b : Bool) := if b then Shift.near else Shift.far

theorem K_comm (b : Bool) (x y : ℝ) : archK b x y = archK b y x := by
  cases b
  · simp only [archK,Bool.false_eq_true,ite_false,oppEnd]
    rw [add_comm x]
    ring
  simp only [archK,ite_true,sameEnd]
  rw [min_comm,abs_sub_comm]
  ring

theorem K_pair (b : Bool) (J : JumpTest) {p X : ℝ} (hp : 0 < p) (hx : 1 ≤ X) :
    J.PairValue 1 X (Kd b p) (J.ends 1 X (archK b p⁻¹)) := by
  cases b
  · exact J.pairEnd one_pos hx (far_int p 1 X) (fun a ha hab => far_value hp ha hab)
  exact J.pairEnd one_pos hx (near_int p 1 X) (fun a ha hab => near_value hp ha hab)

def response (b : Bool) (B t : ℝ) (T : JumpTest) (u : ℝ) :=
  T.ends B t (fun y => Kd b y⁻¹ u)

theorem outer_eval (b : Bool) (J T : JumpTest) {X B t : ℝ} (hx : 1 ≤ X)
    (hb : 0 < B) (ht : B ≤ t) :
    Pair.Eval 1 X (fun u => J.eval u * response b B t T u / u^2)
      (block 1 X B t (archK b) J T) := by
  rw [block_flip,show (fun x y => archK b y x) = archK b from funext fun x => funext fun y => K_comm b y x]
  simp only [response,block,JumpTest.ends,inv_inv]
  have h := JumpTest.PairValue.sum (J:=J) (T.trunc t) (fun i _ =>
    (((K_pair b J (show 0 < max B (T.pos i) from lt_max_of_lt_left hb) hx).sub
      (K_pair b J (hb.trans_le ht) hx)).scale (T.coeff i)))
  exact ⟨h.1,h.2⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.outer_eval
