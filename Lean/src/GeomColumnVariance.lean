import GeomIndependent

/- The two independent alphabets giving an ordinary column are the
   per-sheet samples and the noise seeds. Each alphabet is centered
   separately. The terminal has only noise. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Ordinary
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Joint.Noise Real NumberField
open scoped Classical BigOperators

section
variable {J K X Ω I F : Type} [Fintype J] [Fintype K] [Fintype X] [Fintype Ω]
  [Nonempty X] [Nonempty Ω] [Fintype I] [Fintype F]

def column (s : I ↪ J) (u : F ↪ K) (f : X → ℂ) (h : Ω → ℂ)
    (z : I → ℂ) (w : F → ℂ) (p : (J → X) × (K → Ω)) :=
  (∑ i, z i * center f (p.1 (s i))) + ∑ i, w i * center h (p.2 (u i))

theorem two_parts (s : I ↪ J) (u : F ↪ K) (f : X → ℂ) (h : Ω → ℂ)
    (hh : ∀ a, ‖h a‖ = 1) (z : I → ℂ) (w : F → ℂ) :
    (𝔼 p, ‖column s u f h z w p‖^2) ≤
      (∑ i, ‖z i‖^2 * (𝔼 x, ‖f x‖^2)) + ∑ i, ‖w i‖^2 := by
  unfold column
  rw [← univ_product_univ,expect_product,expect_comm]
  refine le_trans (expect_le_expect fun x _ => centered_sum univ s (fun _ => f) z
    (∑ i, w i * center h (x (u i)))) ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine add_le_add le_rfl ?_
  simpa [hh] using centered_sum univ u (fun _ => h) w 0

end

variable {D E X J K Ω F : Type} [Field E] [NumberField E] [Fintype D] [Fintype X]
  [Fintype J] [Fintype K] [Fintype Ω] [Nonempty X] [Nonempty Ω] [Fintype F]
  {A : Env X} {n : ℕ} (P : Mux E A Unit D 1) (i : D)
  (v : InfinitePlace E) (g : Fin (n+1) → Factor)

omit [Fintype D] [Nonempty X] [Fintype J] [Fintype K] [Fintype Ω] [Nonempty Ω] [Fintype F] in
theorem normalize (a : Factor) (r : ℝ) (hr : r ≤ noise (P.win i)) :
    let f := fun x => v.embedding (((P.win i).x x : E)/(P.win i).d)
    (exp (low P a v i + (P.win i).tau) * v ((P.win i).d : E))^2 *
      (𝔼 x, ‖f x‖^2) + r * (exp (low P a v i)*v ((P.win i).d : E))^2 ≤
      2 * charge P a v i := by
  dsimp only
  have he := calibrate P a v i
  have hh : scale (P.win i) v = noise (P.win i) + exp (2*(P.win i).tau) *
      (𝔼 x, ‖v.embedding (((P.win i).x x : E)/(P.win i).d)‖^2) := by
    simp only [InfinitePlace.norm_embedding_eq]
    have h : (Fintype.ofFinite X) = (inferInstance : Fintype X) := Subsingleton.elim _ _
    unfold scale
    rw [h]
  rw [hh] at he
  rw [exp_add]
  have hx := mul_le_mul_of_nonneg_right hr
    (sq_nonneg (exp (low P a v i)*v ((P.win i).d : E)))
  rw [show (2:ℝ) = (↑(2:ℕ)) by norm_num,exp_nat_mul,exp_nat_mul] at he
  linarith only [hx,he]

omit [Fintype D] in
set_option maxHeartbeats 500000 in
theorem column_bound (s : Fin (n+1) ↪ J) (u : Fin (n+2) × F ↪ K)
    (h : Ω → ℂ) (hh : ∀ a, ‖h a‖ = 1)
    (z : Fin (n+1) → ℂ) (w : Fin (n+2) × F → ℂ)
    (hz : ∀ j, ‖z j‖ = exp (low P (g j) v i + (P.win i).tau) * v ((P.win i).d : E))
    (hw : ∀ (j : Fin (n+1)) a, ‖w (j.castSucc,a)‖ = exp (low P (g j) v i)*v ((P.win i).d : E))
    (hf : (Fintype.card F:ℝ) ≤ noise (P.win i)) :
    let f := fun x => v.embedding (((P.win i).x x : E)/(P.win i).d)
    (𝔼 p, ‖column s u f h z w p‖^2)/2 ≤ (∑ j, charge P (g j) v i) +
      (∑ a, ‖w (Fin.last _,a)‖^2)/2 := by
  intro f
  have H := two_parts s u f h hh z w
  rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc (fun j => ∑ a, ‖w (j,a)‖^2),
    ← add_assoc,← sum_add_distrib] at H
  have he (j : Fin (n+1)) : ‖z j‖^2 * (𝔼 x, ‖f x‖^2) +
      ∑ a, ‖w (j.castSucc,a)‖^2 ≤ 2 * charge P (g j) v i := by
    simp only [hz,hw,sum_const,card_univ,nsmul_eq_mul]
    exact normalize P i v (g j) _ hf
  have hl := sum_le_sum (s := univ) (fun j _ => he j)
  rw [← mul_sum] at hl
  linarith only [H,hl]

end Erdos137.Relative.Multiplex.Ordinary
#print axioms Erdos137.Relative.Multiplex.Ordinary.column_bound
