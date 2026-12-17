import ScalarFrameInvert

namespace Erdos137.Scalar.Frame.Reverse
open NumberField Module Matrix Finset
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [NumberField E]

def ceilingDet (I : Type) [Fintype I] [DecidableEq I] (B : ℝ) := (Fintype.card (Equiv.Perm I) : ℝ)*B^(Fintype.card I)

theorem det_bound (A : Matrix I I ℂ) {B : ℝ} (_hb : 1 ≤ B)
    (ha : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ ceilingDet I B := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hh (σ : Equiv.Perm I) :
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B^(Fintype.card I) := by
    have he : ‖∏ i, A (σ i) i‖ ≤ B^(Fintype.card I) := by
      rw [norm_prod]
      exact (prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
        (fun i _ => ha (σ i) i)).trans_eq (by simp)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using he
  exact (sum_le_sum (s:=univ) (fun σ _ => hh σ)).trans_eq (by simp [ceilingDet])

theorem adj_bound (A : Matrix I I ℂ) {B : ℝ} (hb : 1 ≤ B)
    (ha : ∀ i j, ‖A i j‖ ≤ B) (i j : I) : ‖A.adjugate i j‖ ≤ ceilingDet I B := by
  rw [adjugate_apply]
  refine det_bound _ hb ?_
  intro k l
  by_cases h : k = j
  · by_cases g : l = i <;> simp [h,g,hb,zero_le_one.trans hb]
  rw [Matrix.updateRow_ne h]
  exact ha k l

theorem integral_lower (x : 𝓞 E) (hx : x ≠ 0)
    {D : ℝ} (h : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (x:E)‖ ≤ D) (v : E →ₐ[ℚ] ℂ) :
    1 ≤ ‖v (x:E)‖ * D^(finrank ℚ E - 1) := by
  have hi : 1 ≤ ((Algebra.norm ℤ x).natAbs:ℝ) := by
    exact_mod_cast (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hx :
      Algebra.norm ℤ x ≠ 0))
  have he : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x:E))‖ = ((Algebra.norm ℤ x).natAbs:ℝ) := by
    rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  rw [← he,Algebra.norm_eq_prod_embeddings,norm_prod,← mul_prod_erase _ _ (mem_univ v)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((prod_le_prod₀ (s:=univ.erase v) (fun _ _ => norm_nonneg _) (fun σ _ => h σ)).trans_eq
      (by simp)) (norm_nonneg _))

theorem integral_inv (A : Matrix I I (𝓞 E)) (hd : A.det ≠ 0)
    {B : ℝ} (hb : 1 ≤ B) (ha : ∀ (v : E →ₐ[ℚ] ℂ) i j, ‖v (A i j:E)‖ ≤ B)
    (v : E →ₐ[ℚ] ℂ) (i j : I) :
    let f := v.toRingHom.comp (algebraMap (𝓞 E) E)
    ‖(A.map f)⁻¹ i j‖ ≤ (ceilingDet I B)^(finrank ℚ E) := by
  intro f
  have h₁ (σ : E →ₐ[ℚ] ℂ) : ‖σ (A.det:E)‖ ≤ ceilingDet I B := by
    let g := σ.toRingHom.comp (algebraMap (𝓞 E) E)
    change ‖g A.det‖ ≤ _
    rw [RingHom.map_det]
    exact det_bound _ hb (ha σ)
  have h₂ := integral_lower A.det hd h₁ v
  change 1 ≤ ‖f A.det‖ * _ at h₂
  rw [RingHom.map_det] at h₂
  change 1 ≤ ‖(A.map f).det‖ * _ at h₂
  have hn : (A.map f).det ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at h₂
    exact (not_le.mpr zero_lt_one) h₂
  have hp := norm_pos_iff.mpr hn
  have h₃ : ‖(A.map f).det‖⁻¹ ≤ (ceilingDet I B)^(finrank ℚ E - 1) :=
    (inv_le_iff_one_le_mul₀' hp).mpr h₂
  have h₄ := adj_bound (A.map f) hb (ha v) i j
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,norm_mul,Ring.inverse_eq_inv,norm_inv]
  refine (mul_le_mul h₃ h₄ (norm_nonneg _) ((inv_nonneg.mpr hp.le).trans h₃)).trans_eq ?_
  rw [← pow_succ,Nat.sub_add_cancel (Module.finrank_pos (R:=ℚ) (M:=E))]

end
end Erdos137.Scalar.Frame.Reverse
