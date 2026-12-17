import UpCells
import UpInside

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Shift.Pair
open Erdos137.Price Finset NumberField MeasureTheory
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {E : Type} [Field E] [NumberField E]
    {X : ℕ} {t : ℝ}

def readsAt (f : ℝ → ℝ) (P : JumpTest → ℝ) (t : ℝ) :=
  ∀ J : JumpTest, Eval 1 t (fun u => f (J.eval u)/u^2) (P J)

theorem reads_rank (ht : 1 ≤ t) :
    readsAt id (fun J => second 1 t J.eval) t :=
  fun J => eval_second J one_pos ht

theorem reads_square (ht : 1 ≤ t) :
    readsAt (fun x => x^2) (fun J => contact 1 t J.eval J.eval 1) t := by
  intro J
  have he := down_eval J J 1 one_pos ht
  unfold down at he
  simpa only [Nat.cast_one,div_one,sq] using he

theorem read_integral (hx : 1 ≤ (X:ℝ)) (ht : (X:ℝ) ≤ t)
    (V U : I → Actual E) (σ : Gal(E/ℚ))
    (f : ℝ → ℝ) (P : JumpTest → ℝ) (hp : readsAt f P t) (g : Cell X → ℝ)
    (hc : ∀ u : ℝ, ∀ (h : 1 ≤ u) (h' : u < X),
      (∑ i, (f (observe t (V i) σ u) - f (observe t (U i) σ u))) = g (currentCell h h'))
    (he : ∀ u : ℝ, (X:ℝ) ≤ u →
      (∑ i, (f (observe t (V i) σ u) - f (observe t (U i) σ u))) = 0) :
    (∑ i, (P (V i σ) - P (U i σ))) = ∑ c, cellMass c*g c := by
  have hh := Eval.sum univ (fun i _ => (hp (V i σ)).sub (hp (U i σ)))
  rw [← hh.val,← (weighted_cells hx ht g).val,
    intervalIntegral.integral_of_le (hx.trans ht),intervalIntegral.integral_of_le (hx.trans ht),
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  simp only [← sub_div,← sum_div]
  by_cases h : u < X
  · rw [eval_cell hu.1 h]
    exact congrArg (· / u^2) (by simpa only [observe,ite_eq_left hu.2] using hc u hu.1 h)
  rw [eval_beyond (le_of_not_gt h)]
  have hz := he u (le_of_not_gt h)
  simp only [observe,ite_eq_left hu.2] at hz
  rw [hz,zero_div]

end
end Erdos137.Up
#print axioms Erdos137.Up.read_integral
