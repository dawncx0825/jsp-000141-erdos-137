import ScalarFrameAdjusted

namespace Erdos137.Scalar.Frame.Cold
open Finset NumberField Matrix
open scoped Classical BigOperators
noncomputable section
variable {K X I : Type} [Field K] [NumberField K] [Fintype I] {n : ℕ}
  (b : Fin n → X → 𝓞 K) (B : Matrix (Fin n) I (𝓞 K))
  (U : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ) (μ : (K →+* ℂ) → I → ℂ)

def overC (σ : K →+* ℂ) := B.map (fun x => σ x)

def estimate (i : Fin n) (x : X) (σ : K →+* ℂ) : ℂ :=
  σ (b i x) - ∑ j, U σ i j * (σ (b j x) - (overC B σ *ᵥ μ σ) j)

theorem estimate_prior (hl : ∀ σ, (U σ).IsLowerTriangular) (hu : ∀ σ i, U σ i i = 1) :
    PriorOnly b (estimate b B U μ) := by
  intro i x y h
  funext σ
  have eqn (a b c d : ℂ) (e : a-c=b-d) : a-b=c-d := by linear_combination e
  rw [estimate,estimate]
  apply eqn
  rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu,one_mul,one_mul,sub_sub_sub_cancel_right]
  intro j _ hj
  rcases lt_or_gt_of_ne hj with he|he
  · rw [h j he,sub_self]
  · rw [hl σ he,zero_mul,zero_mul,sub_self]

theorem estimate_error (f : I → X → 𝓞 K)
    (hb : ∀ i x, b i x = (B *ᵥ fun j => f j x) i)
    (i : Fin n) (x : X) (σ : K →+* ℂ) :
    σ (b i x) - estimate b B U μ i x σ =
      ∑ j, (U σ * overC B σ) i j * (σ (f j x) - μ σ j) := by
  rw [estimate,sub_sub_cancel]
  change _ = ((U σ * overC B σ) *ᵥ ((fun j => σ (f j x)) - μ σ)) i
  rw [← mulVec_mulVec,mulVec_sub]
  refine sum_congr rfl fun j _ => ?_
  rw [hb]
  simp [mulVec,dotProduct,overC]

variable [Fintype X]

theorem estimate_moment (f : I → X → 𝓞 K)
    (hb : ∀ i x, b i x = (B *ᵥ fun j => f j x) i)
    (i : Fin n) (σ : K →+* ℂ)
    (ho : OrthogonalInputs (fun j x => σ (f j x) - μ σ j))
    (S : I → ℝ) (hS : ∀ j, (𝔼 x, ‖σ (f j x) - μ σ j‖^2) ≤ S j ^ 2) :
    (𝔼 x, ‖σ (b i x) - estimate b B U μ i x σ‖^2) ≤
      ∑ j, ‖(U σ * overC B σ) i j‖^2 * S j ^ 2 := by
  simp_rw [estimate_error b B U μ f hb]
  exact moment_bound ho _ S hS

end
end Erdos137.Scalar.Frame.Cold
