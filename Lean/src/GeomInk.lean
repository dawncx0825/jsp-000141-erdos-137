import GeomEchoArm
import GeomNodeApprox

/- Integrality at every finite place and uniform error on the full
   polydisk for the same deformed polynomial. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open MvPolynomial Gauss Finset NumberField
open scoped Classical
variable {K α : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
    {r : α → ℝ} {ε : ℝ}

theorem finite_coeff {P : MvPolynomial α K} (h : P ∈ intPoly α K) (v : FinPlace K)
    (d : α →₀ ℕ) : v.abv (P.coeff d) ≤ 1 :=
  v.abv_le_one ⟨_,intPoly_coeff h d⟩

omit [NumberField K] in
theorem warp_int {P : MvPolynomial α K} (h : P ∈ intPoly α K) :
    warp P ∈ intPoly (Option α) K :=
  mul_mem (sub_mem (one_mem _) (intPoly_X _)) (integral_rename h _)

theorem disk_bound (P : MvPolynomial α ℂ) (r : α → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : α → ℂ, (∀ i, ‖z i‖ ≤ r i) → ‖eval z P‖ ≤ B := by
  refine ⟨1 + ∑ d ∈ P.support, |mon d r| * ‖P.coeff d‖,by positivity,fun z hz => ?_⟩
  rw [expand_eval P z (s := P.support) Subset.rfl]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun d _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((mon_le r z hz d).trans (le_abs_self _))
      (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))

def Close (σ : K →+* ℂ) (r : α → ℝ) (ε : ℝ) (P : MvPolynomial α ℂ)
    (Q : MvPolynomial (Option α) K) :=
  ∃ η : ℝ, 0 < η ∧ ∀ z : Option α → ℂ, (∀ i, ‖z (some i)‖ ≤ r i) → ‖z none‖ ≤ η →
    ‖eval₂Hom σ z Q - eval (z ∘ some) P‖ < ε

structure Paint (σ : K →+* ℂ) (r : α → ℝ) (ε : ℝ) (P : MvPolynomial α ℂ) where
  Q : MvPolynomial α K
  integral : Q ∈ intPoly _ _
  support : Q.support ⊆ P.support
  close : Close σ r ε P (warp Q)

omit [NumberField K] in
theorem paint (hd : DenseRange (σ.comp (algebraMap (𝓞 K) K))) (hr : ∀ i, 0 ≤ r i)
    (he : 0 < ε) (P : MvPolynomial α ℂ) : Nonempty (Paint σ r ε P) := by
  obtain ⟨Q,hQ,h⟩ := approximate_poly _ hd r hr P (half_pos he)
  obtain ⟨B,hB,hb⟩ := disk_bound P r
  refine ⟨⟨MvPolynomial.map (algebraMap (𝓞 K) K) Q,⟨Q,rfl⟩,
    (support_map_subset _ _).trans hQ,ε/2 / (ε/2+B),by positivity,?_⟩⟩
  intro z hz hz'
  let x := eval₂Hom (σ.comp (algebraMap (𝓞 K) K)) (z ∘ some) Q
  let y := eval (z ∘ some) P
  have h₁ : ‖x-y‖ < ε/2 := h _ hz
  have h₂ : ‖x‖ ≤ ε/2+B :=
    (norm_le_norm_sub_add x y).trans (add_le_add h₁.le (hb _ hz))
  have h₃ : ‖z none*x‖ ≤ ε/2 := by
    rw [norm_mul]
    exact (mul_le_mul hz' h₂ (norm_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  rw [warp,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename,eval₂Hom_map_hom]
  change ‖(1-z none)*x-y‖ < ε
  rw [show (1-z none)*x-y = x-y-z none*x by ring]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add_of_lt_of_le h₁ h₃).trans_eq
    (add_halves ε))

omit [NumberField K] in
theorem Paint.main {I : Type} {U L : Mat I} {w : α → ℝ} (t : Node.Tri w U L)
    {P : MvPolynomial α ℂ} (Q : Paint σ r ε P) (k i : I) :
    t.deform k i Q.Q ∈ intPoly _ _ := by
  refine add_mem ?_ (warp_int Q.integral)
  split
  · exact intPoly_X _
  exact zero_mem _

omit [NumberField K] in
theorem Paint.wire {I : Type} [Fintype I] {U L : Mat I} {w : α → ℝ}
    (t : Node.Tri w U L) (N : Node I) (Z : I → I → Node.Pol α) (n : ℕ) (k i : I)
    (Q : Paint σ r ε (t.remainder N Z n k i)) :
    Close σ r ε (N.transmitted U L Z t.d n k i) (t.deform k i Q.Q) := by
  obtain ⟨η,hη,h⟩ := Q.close
  refine ⟨η,hη,fun z hz hz' => ?_⟩
  have he := h z hz hz'
  unfold Node.Tri.remainder at he
  rw [map_sub] at he
  unfold Node.Tri.deform
  rw [map_add]
  have h₁ : eval₂Hom σ z (if k = i then X (some (t.coord i)) else 0) =
      eval (z ∘ some) (if k = i then X (t.coord i) else 0) := by
    split <;> simp
  rw [h₁,add_comm,add_sub_assoc,← neg_sub,← sub_eq_add_neg]
  exact he

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.paint
#print axioms Erdos137.Relative.Hermite.Paint.wire
