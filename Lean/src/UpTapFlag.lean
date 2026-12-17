import UpTapRead
/- Finite-dimensional extension of NeutralSubstitution.RowRealization
   in OpenAI math d8a83e95 (Apache-2.0). -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open NeutralSubstitution (tapped_conj)
variable {y : I → W.Val (fun _ => 𝓞 K)} [L.WindowLaws]

theorem plain (σ : Gal(K/ℚ)) (x : I → K)
    (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (x i) ≤ 1) :
    realizes W c D t x (σ • y) := by
  refine combine (σ • y) x (fun _ => D.up 0 t) (fun _ => D.window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (x i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))

def applied (H : Matrix I I (𝓞 K)) (y : I → W.Val (fun _ => 𝓞 K))
    (i : I) : W.Val (fun _ => 𝓞 K) := fun j ω => ∑ k, H i k * y k j ω

def conjugate (σ : Gal(K/ℚ)) (H : Matrix I I (𝓞 K)) : Matrix I I K :=
  Matrix.of fun i k => σ (H i k)

omit [L.WindowLaws] in
theorem expand (σ : Gal(K/ℚ)) (H : Matrix I I (𝓞 K)) (P : Matrix I I K) (l : I)
    (j) (ω) :
    ∑ k, (P * conjugate σ H) l k * ((σ • y) k j ω:K) =
    ∑ i, P l i * ((σ • applied H y) i j ω:K) := by
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change _ = P l i * σ ((∑ k, H i k * y k j ω : 𝓞 K) : K)
  simp only [map_sum,map_mul,mul_sum,mul_assoc]
  rfl

theorem flagged (hk : 0 < κ) (σ : Gal(K/ℚ)) (H : Matrix I I (𝓞 K))
    (d : I → ℝ) (P : Matrix I I K)
    (hy : ∀ i, W.HasTapMod c (t + d i) 0 (applied H y i))
    (h : ∀ i k u, D.lo ≤ u → u ≤ D.hi → v.abv (P i k) ≤ exp (u * d k)) (l : I) :
    realizes W c (D.scale κ hk) t ((P * conjugate σ H) l) (σ • y) := by
  refine combine (σ • applied H y) (P l) (fun i => (D.scale κ hk).up 0 (t+d i))
    (fun _ => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (expand σ H P l) ?_
  intro i hi r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  have h₁ := h l i (r/κ) ((le_div_iff₀' hk).mpr hr.1) ((div_le_iff₀' hk).mpr hr.2.le)
  have h₂ := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hi)).mpr h₁) hk.le
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at h₂
  linarith

end
end Erdos137.Taps
#print axioms Erdos137.Taps.plain
#print axioms Erdos137.Taps.flagged
