import GeomRational
import OAI.NumberTheory.Beal.Gauss.Coefficients
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-! P §A5 in the two-state arrangement of S §A5. The second state
specializes D=1, hence has only one group, the entire cold coefficient.
Its cut is impossible once the distinguished coefficient is accurate.
The remaining cut keeps the actual sums of tensors and bounds the
archimedean ℓ¹ norm used by Core.pf. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real
open scoped Classical BigOperators
noncomputable section

variable {A X I : Type} [Field A] [Fintype X] [Fintype I]

def discard (D : I → X → A) (u : I → ℝ) (b : ℝ) :=
  ∑ j, if u j ≤ b then D j else 0

theorem cold_discard {B : Type} [Field B] (p : PriceAt B) (e : A →+* B)
    (L : Layout Plane X) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (D : I → X → A) (u : I → ℝ) (b a : ℝ)
    (hc : ∀ j, D j ≠ 0 → p.price.real L (e ∘ D j) ≤ a + u j)
    (hn : discard D u b ≠ 0) :
    p.price.real L (e ∘ discard D u b) ≤
      a + b + Flat.width s * log (Fintype.card I) := by
  let T (j : I) := if u j ≤ b then e ∘ D j else (0 : X → B)
  have he : e ∘ discard D u b = ∑ j, T j := by
    funext x
    simp only [Function.comp_apply,discard,Finset.sum_apply,map_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold T
    split <;> simp
  have h : ∑ j, T j ≠ 0 := by
    rw [← he]
    exact fun h' => hn (funext fun x => (map_eq_zero e).mp (congrFun h' x))
  obtain ⟨j,hj,ht⟩ := p.price.exists_term_real hs hL h
  have hu : u j ≤ b := by by_contra hn'; simp [T,hn'] at hj
  simp only [T,ite_eq_left hu] at hj ht
  have hd : D j ≠ 0 := fun hh => hj (by rw [hh]; funext; exact map_zero _)
  rw [he]
  exact ht.trans (add_le_add ((hc j hd).trans (by gcongr)) le_rfl)

theorem second_state {n ε δ C C₂ a v z : ℝ} (hn : 0 < n) (he : 2*ε < δ)
    (ha : a + n*(C-ε) ≤ z) (hb : z ≤ a + n*(C₂+ε)+v) :
    n*(C-δ) < n*C₂+v := by
  linarith only [ha,hb,mul_lt_mul_of_pos_left he hn]

theorem remainder (σ : A →+* ℂ) (D : I → X → A) (u : I → ℝ)
    {q t n v C C₁ C₂ M δ : ℝ} (hq : 0 ≤ q) (ht : 0 < t)
    (hv : n*(C-δ) ≤ n*C₂+v)
    (ha : ∀ j, ∑ x, ‖σ (D j x)‖ ≤ exp (n*M - (u j+q*v)/t)) :
    (∑ x, ‖σ (((∑ j, D j) - discard D u (n*(C-δ)-n*C₁)) x)‖) ≤
      Fintype.card I * exp ((n/t)*(t*M+(C₁-C)+q*(C₂-C)+(1+q)*δ)) := by
  let b := n*(C-δ)-n*C₁
  let U (j : I) := if u j ≤ b then (0 : X → A) else D j
  have e : (∑ j, D j) - discard D u b = ∑ j, U j := by
    rw [discard,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold U
    split <;> simp
  rw [e]
  simp only [Finset.sum_apply,map_sum]
  refine (sum_le_sum (fun x _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  let W := (n/t)*(t*M+(C₁-C)+q*(C₂-C)+(1+q)*δ)
  have h (j : I) : (∑ x, ‖σ (U j x)‖) ≤ exp W := by
    unfold U
    split
    · simp [exp_pos W |>.le]
    · rename_i hu
      apply (ha j).trans
      rw [exp_le_exp]
      unfold W
      change ¬ u j ≤ n*(C-δ)-n*C₁ at hu
      field_simp
      linarith only [not_le.mp hu,mul_le_mul_of_nonneg_left hv hq]
  exact (sum_le_sum (fun j _ => h j)).trans_eq (by simp [W])

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.cold_discard
#print axioms Erdos137.Relative.Newton.remainder
