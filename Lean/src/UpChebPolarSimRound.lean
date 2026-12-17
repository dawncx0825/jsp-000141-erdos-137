import UpChebPolarPlaces
import UpPolarRounded
import UpChebPolarMoney
namespace Erdos137.Calibration
open Finset NumberField Matrix Filter Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem simultaneous_round (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (ι : Type) [Fintype ι], (Fintype.card (ι × Fin n):ℝ) ≤ x^3 →
      ∃ ρ : ι × Fin n → FinPlace K, Function.Injective (fun i => (ρ i).resPrime.val) ∧
      (∀ i, (ρ i).e = 1) ∧ (∀ i, (ρ i).f = 1) ∧
      (∀ i, N < (ρ i).resPrime.val ∧ ((ρ i).resPrime.val:ℝ) ≤ exp (2*x^3)) ∧
      ∀ (S : (K →+* ℂ) → Fin n → ℝ),
      (∀ σ i, S σ i ∈ Set.Icc (exp (-(x^2))) (exp (x^2))) → (∀ σ, S (star σ) = S σ) →
      ∀ M : ι → Matrix (Fin n) (Fin n) (𝓞 K),
      (∀ s, IsUnit (M s)) → (∀ s (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (M s i j:K)‖ ≤ exp (x^2)) →
      ∃ R : ι → Matrix (Fin n) (Fin n) (𝓞 K),
        (∀ s, (R s).IsLowerTriangular) ∧ (∀ s i, R s i i = (ρ (s,i)).resPrime.val) ∧
        (∀ s, (R s).det ≠ 0) ∧ (∀ s, IsUnit (dual (R s) (M s))) ∧
        (∀ s i (σ : K →+* ℂ) j, ‖σ ((R s*M s) i j:K)‖ ≤ exp (3*x^3)) ∧
        ∀ s (H B : ℝ) (h : Fin n → ℝ), h ∈ orderedBox n H →
        ∀ J : Fin (n+n) → ℝ, (∀ i, 0 ≤ J i) →
        mainBill (opposite h H) (rowRate (dual (R s) (M s)) (fun σ => doubled (S σ)) B) J ≤
          rearBill H h (rowRate (M s) S B) (residueRate ρ s) +
            n*(H*(Module.finrank ℚ K*δ)) := by
  filter_upwards [PrimeSplit.many_polar_split K N,rounded_bill K n hd] with x hp hr
  intro ι _ hi
  obtain ⟨ρ,hρ,hu⟩ := hp (ι × Fin n) hi
  refine ⟨ρ,hρ,fun i => (hu i).2.1,fun i => (hu i).2.2.1,
    fun i => ⟨(hu i).2.2.2.1,(hu i).2.2.2.2.2⟩,?_⟩
  intro S hS hs M hM hm
  choose R ht hQ hdet hunit hb he using fun s => hr (M s) S (hM s) (hm s) hS hs
    (fun i => (ρ (s,i)).resPrime.val) (fun i => (hu (s,i)).2.2.2.2)
  exact ⟨R,ht,hQ,hdet,hunit,fun s i σ j => hb s σ i j,he⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.simultaneous_round
