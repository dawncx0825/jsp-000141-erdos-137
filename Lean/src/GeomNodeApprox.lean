import GeomHermiteCauchy
import GeomScoreWarp

/- Approximation of a finite polynomial on the entire closed polydisk.
   Work over the ring of allowed coefficients itself, to preserve
   integrality through further algebraic operations. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss MvPolynomial Finset
open scoped Classical
variable {α A : Type} [CommRing A]

theorem mon_le (r : α → ℝ) (z : α → ℂ) (hz : ∀ i, ‖z i‖ ≤ r i)
    (d : α →₀ ℕ) : ‖mon d z‖ ≤ mon d r := by
  simp only [mon,Finsupp.prod,norm_prod,norm_pow]
  exact prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) _)

theorem approximate_poly (σ : A →+* ℂ) (hd : DenseRange σ)
    (r : α → ℝ) (hr : ∀ i, 0 ≤ r i) (P : MvPolynomial α ℂ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial α A, Q.support ⊆ P.support ∧
      ∀ z : α → ℂ, (∀ i, ‖z i‖ ≤ r i) → ‖eval₂Hom σ z Q - eval z P‖ < ε := by
  let s := P.support
  let B := ∑ d ∈ s, mon d r
  have hn (d : α →₀ ℕ) : 0 ≤ mon d r :=
    prod_nonneg fun i _ => pow_nonneg (hr i) _
  have hB : 0 ≤ B := sum_nonneg fun d _ => hn d
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose a ha using fun d => Metric.denseRange_iff.mp hd (P.coeff d) δ hδ
  let Q : MvPolynomial α A := ∑ d ∈ s, monomial d (a d)
  refine ⟨Q, ?_, ?_⟩
  · intro d h
    obtain ⟨d',hd',hdd⟩ := mem_support_sum h
    have heq : d = d' := mem_singleton.mp (support_monomial_subset hdd)
    exact heq.symm ▸ hd'
  intro z hz
  unfold Q
  rw [expand_eval P z (s := s) (by exact Subset.rfl), map_sum, ← sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ d ∈ s, mon d r * δ := by
      refine sum_le_sum fun d _ => ?_
      have h : ‖σ (a d) - P.coeff d‖ < δ := by
        simpa only [dist_comm (P.coeff d), dist_eq_norm] using ha d
      rw [eval₂Hom_monomial, mul_comm (σ _), mon, ← mul_sub, norm_mul]
      exact mul_le_mul (mon_le r z hz d) h.le (norm_nonneg _) (hn d)
    _ = B * δ := (sum_mul ..).symm
    _ < (B+1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.approximate_poly
