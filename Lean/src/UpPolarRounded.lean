import UpPolarDualBill
import UpOrthoWide
namespace Erdos137.Calibration
open Finset NumberField Matrix Filter Real
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : ℝ}

theorem opposite_order {h : Fin n → ℝ} (hh : h ∈ orderedBox n H) (hH : 0 ≤ H) :
    opposite h H ∈ orderedBox (n+n) H := by
  have hn (i : Fin n) : 0 ≤ H - h i := sub_nonneg.mpr (hh.2 i).2
  constructor
  · intro i j hij
    obtain ⟨a,rfl⟩ := (dualOrder n).surjective i
    obtain ⟨b,rfl⟩ := (dualOrder n).surjective j
    simp only [opposite,Equiv.symm_apply_apply]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply sub_le_sub_left
        apply hh.1
        change (a.rev.castAdd n) ≤ (b.rev.castAdd n) at hij
        have hr : a.rev ≤ b.rev := Fin.le_def.mpr (Fin.le_def.mp hij)
        simpa using hr
      | inr b => exact hn a
    | inr a =>
      cases b with
      | inl b =>
        change Fin.natAdd n a ≤ b.rev.castAdd n at hij
        have := Fin.le_def.mp hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      | inr b => exact le_rfl
  intro i
  obtain ⟨a,rfl⟩ := (dualOrder n).surjective i
  simp only [opposite,Equiv.symm_apply_apply]
  cases a with
  | inl a => exact ⟨hn a,sub_le_self _ (hh.2 a).1⟩
  | inr a => exact ⟨le_rfl,hH⟩

theorem rounded_bill (K : Type) [Field K] [NumberField K] (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (M : Matrix (Fin n) (Fin n) (𝓞 K)) (S : (K →+* ℂ) → Fin n → ℝ),
      IsUnit M → (∀ (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (M i j:K)‖ ≤ exp (x^2)) →
      (∀ σ i, S σ i ∈ Set.Icc (exp (-(x^2))) (exp (x^2))) → (∀ σ, S (star σ) = S σ) →
      ∀ Q : Fin n → ℕ, (∀ i, (Q i:ℝ) ∈ Set.Icc (exp (x^3)) (exp (2*x^3))) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 K),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧ R.det ≠ 0 ∧ IsUnit (dual R M) ∧
        (∀ (σ : K →+* ℂ) i j, ‖σ ((R*M) i j:K)‖ ≤ exp (3*x^3)) ∧
        ∀ (H B : ℝ) (h : Fin n → ℝ), h ∈ orderedBox n H →
        ∀ J : Fin (n+n) → ℝ, (∀ i, 0 ≤ J i) →
        mainBill (opposite h H) (rowRate (dual R M) (fun σ => doubled (S σ)) B) J ≤
          rearBill H h (rowRate M S B) (fun i => Module.finrank ℚ K * Real.log (Q i)) +
            n*(H*(Module.finrank ℚ K*δ)) := by
  filter_upwards [wide_dual K n hd] with x hx
  intro M S hM hm hs hs' Q hQ
  obtain ⟨R,ht,hq,hr,hu,hb,hγ⟩ := hx M S hM hm hs hs' Q hQ
  exact ⟨R,ht,hq,hr,hu,hb,fun _ B h hh J hj => dual_bill M R S Q B h hh.2 hd.le hγ J hj⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.opposite_order
#print axioms Erdos137.Calibration.rounded_bill
