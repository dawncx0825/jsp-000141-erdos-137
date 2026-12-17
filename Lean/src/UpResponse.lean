import UpWeight

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory
open scoped Classical
noncomputable section
variable {u B t : ℝ}

theorem response_int (b : Bool) (J : JumpTest) (hu : 0 < u) (hb : u < B) (ht : B ≤ t) :
    Pair.Eval B t (fun v => J.eval v * weight b u v) (response b B t J u) := by
  let f := fun v => weight b u v * v^2
  have hp := hu.trans hb
  have hi := weight_int b hu hb ht
  have he : J.PairValue B t f (response b B t J u) := by
    refine ⟨J.int_weighted hp ht hi,?_⟩
    trans ∫ v in B..t, ∑ i ∈ J.trunc t, J.slice i f v
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ht] at hv
      exact J.expand hv.2 f
    rw [intervalIntegral.integral_finsetSum fun i _ => J.slice_int i hp ht hi,response,JumpTest.ends]
    refine sum_congr rfl fun i h => ?_
    have hh := max_le ht (J.mem_trunc.mp h)
    rw [J.slice_val i ht (fun _ => f),above,ite_eq_left hh,inv_inv,inv_inv]
    exact congrArg (J.coeff i * ·) (weight_integral b hu (lt_max_of_lt_left hb) hh)
  have hh (v : ℝ) (hv : B ≤ v) : J.eval v * f v / v^2 = J.eval v * weight b u v := by
    unfold f
    rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero 2 (hp.trans_le hv).ne')]
  refine ⟨he.1.congr_uIoo ?_,?_⟩
  · rw [Set.uIoo_of_le ht]
    exact fun v hv => hh v hv.1.le
  refine Eq.trans ?_ he.2
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  exact fun v hv => (hh v hv.1).symm

variable {I : Type} [Fintype I] (V W P Q : I → JumpTest)

def integrand (b : Bool) (B t u : ℝ) :=
  ∑ i, ((V i).eval u * response b B t (W i) u / u^2 -
        (P i).eval u * response b B t (Q i) u / u^2)

theorem net_eval (b : Bool) {X : ℝ} (hx : 1 ≤ X) (hb : 0 < B) (ht : B ≤ t) :
    Pair.Eval 1 X (integrand V W P Q b B t)
      (netBlock 1 X B t (archK b) V W P Q) := by
  rw [netBlock,← sum_sub_distrib]
  exact Pair.Eval.sum univ fun i _ =>
    (outer_eval b (V i) (W i) hx hb ht).sub (outer_eval b (P i) (Q i) hx hb ht)

theorem net_response (b : Bool) (hu : 0 < u) (hb : u < B) (ht : B ≤ t) :
    integrand V W P Q b B t u =
      (∫ v in B..t, netProd V W P Q u v * weight b u v) / u^2 := by
  have he := Pair.Eval.sum univ (fun i _ =>
    ((response_int b (W i) hu hb ht).mul ((V i).eval u)).sub
    ((response_int b (Q i) hu hb ht).mul ((P i).eval u)))
  have hh := he.val
  simp only [netProd,product,sub_mul,sum_mul,← sum_sub_distrib,mul_assoc,integrand,← sum_div,
    ← sub_div] at hh ⊢
  rw [hh]

end
end Erdos137.Up
#print axioms Erdos137.Up.net_eval
#print axioms Erdos137.Up.net_response
