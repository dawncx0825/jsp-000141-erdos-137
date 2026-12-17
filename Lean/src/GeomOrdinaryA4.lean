import GeomAngular

/- The affine term has exactly the variance bound plus its squared
   residual. Its cost tends to zero uniformly in b and the torus. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology

namespace Ordinary
open Joint.Noise
variable {J K X Ω I F : Type} [Fintype J] [Fintype K] [Fintype X] [Fintype Ω]
  [Nonempty X] [Nonempty Ω] [Fintype I] [Fintype F]

theorem coord_zero (f : X → ℂ) (z : ℂ) (i : J) :
    (𝔼 x : J → X, z * center f (x i)) = 0 := by
  rw [Joint.Noise.replace i]
  simp only [Function.update_self,scaled_center,Fintype.expect_const]

theorem column_zero (s : I ↪ J) (u : F ↪ K) (f : X → ℂ) (h : Ω → ℂ)
    (z : I → ℂ) (w : F → ℂ) :
    (𝔼 p, column s u f h z w p) = 0 := by
  unfold column
  rw [← univ_product_univ,expect_product]
  simp only [expect_add_distrib,expect_sum_comm,Fintype.expect_const,coord_zero,sum_const_zero,
    add_zero]

theorem uniform_small {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) (a : ℝ) :
    ∀ᶠ M : ℝ in atTop, (exp (-M/κ)*a)^2/2 ≤ ε := by
  have h : Tendsto (fun M : ℝ => -M/κ) atTop atBot := by
    have t : Tendsto (fun M : ℝ => (-κ⁻¹)*M) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by simp [hk])
    exact t.congr' (.of_forall fun M => by dsimp only; ring)
  have H : Tendsto (fun M : ℝ => (exp (-M/κ)*a)^2/2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((tendsto_exp_atBot.comp h).mul_const a).pow 2).div_const 2
  exact H.eventually (ge_mem_nhds he)

end Ordinary

namespace Gather
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (s : Strand G D n) {κ M ε : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E)
  {b : ℕ} (z : (routing G P g n).Vars b → ℂ) [Fintype X] [Nonempty X]
  (σ : AlgebraicClosure E →+* ℂ)

attribute [local instance] seedFinite signalFinite noiseFinite

theorem centered_zero : (𝔼 x, centered G P g s C v z σ x) = 0 := by
  unfold centered
  refine Eq.trans (expect_congr ?_ (fun _ _ => rfl)) (Ordinary.column_zero _ _ _ _ _ _)
  ext
  simp

def due :=
    (∑ j, Ordinary.charge P ((G.mux P).factor g (Clock.page (path G s) j)) v s.1) +
      Clock.tip (G.mux P) g n (path G s) * extra P s.1

set_option maxHeartbeats 800000 in
theorem ordinary_row (he : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ (b : ℕ) (T : ℝ) (z : (routing G P g n).Vars b → ℂ),
      OnTorus G P g C z κ M (rad G P g hk C v n) →
      ∀ (σ : AlgebraicClosure E →+* ℂ), σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      (𝔼 x, ‖output G P g s C z σ T x‖^2)/2 ≤ due G P g s v + ε := by
  filter_upwards [Ordinary.uniform_small hk he (envelope G P g s C v (rad G P g hk C v n))]
    with M h b T z hz σ hσ
  simp_rw [output_eq G P g s C v z σ hσ T]
  rw [Joint.Noise.translated _ _ (centered_zero G P g s C v z σ),add_div]
  refine add_le_add (column_bound G P g s hk C v z σ hz) (le_trans ?_ h)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (residual_le G P g s C v z σ hσ _ hz) 2) zero_le_two

end Gather
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Gather.ordinary_row
