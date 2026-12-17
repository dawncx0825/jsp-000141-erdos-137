import UpPolarConcave
import UpPolarForced
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {σ L : Type} [Fintype σ] [Nonempty σ] [Fintype L] [Nonempty L]
    {n : ℕ} {H ε : ℝ}

structure Reflected (g J : σ → L → Fin n → ℝ) (I : σ → L → ℝ) (H ε : ℝ) where
  Q : σ → Fin n → ℝ
  F : σ → L → ℝ
  R : σ → L → ℝ
  S : σ → L → ℝ
  D : σ → L → ℝ
  B : L → ℝ
  v : L → ℝ
  Y : L → ℝ
  u : ℝ
  overhead : ℝ
  small : overhead ≤ ε
  sweep : ∀ l, v l - (u*B l - (𝔼 s, extraBill H (innerPoint n H) (J s l) (Q s))/2 + overhead) ≤
    (𝔼 s, F s l)/2 + (𝔼 s, R s l)/2 - (𝔼 s, D s l)
  shift : ∀ l, (𝔼 s, (Y l + H*(∑ i, (g s l i - J s l i))))/2 + u*B l - ε ≤
    v l + (𝔼 s, D s l) - (𝔼 s, S s l)
  front : ∀ s, (𝔼 l, (F s l - S s l - (Y l + I s l))) ≤ ε
  rear : ∀ s, (𝔼 l, (R s l - S s l - rearBill H (innerPoint n H) (g s l) (Q s))) ≤ ε

theorem Reflected.estimate {g J : σ → L → Fin n → ℝ} {I : σ → L → ℝ}
    (A : Reflected g J I H ε) :
    (𝔼 s, 𝔼 l, (mainBill (innerPoint n H) (g s l) (J s l) - I s l)) ≤ 6*ε :=
  averaged_pair _ (fun s l => A.F s l - A.S s l - (A.Y l + I s l))
    (fun s l => A.R s l - A.S s l - rearBill H (innerPoint n H) (g s l) (A.Q s))
    (fun l => forced_pair (innerPoint n H) (fun s => g s l) (fun s => J s l) A.Q
      (fun s => A.F s l) (fun s => A.R s l) (fun s => A.S s l) (fun s => A.D s l)
      (fun s => I s l) H (A.Y l) A.u (A.B l) (A.v l) A.overhead ε
      (A.sweep l) A.small (A.shift l)) A.front A.rear

theorem reflected_selection {M : σ → Type} (allow : ∀ i, M i → Prop)
    (g J : ∀ i, M i → L → Fin n → ℝ) (I : ∀ i, M i → L → (Fin n → ℝ) → ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ ε)
    (hc : ∀ i m, allow i m → ∀ l, ConcaveOn ℝ (orderedBox n H)
      (fun h => mainBill h (g i m l) (J i m l) - I i m l h))
    (hu : ∀ i m, allow i m → ∀ h ∈ orderedBox n H,
      (𝔼 l, I i m l h) ≤ (𝔼 l, mainBill h (g i m l) (J i m l)) + ε)
    (hr : ∀ m : ∀ i, M i, (∀ i, allow i (m i)) →
      Nonempty (Reflected (fun i => g i (m i)) (fun i => J i (m i))
        (fun i l => I i (m i) l (innerPoint n H)) H ε)) :
    ∃ i, ∀ m, allow i m → ∀ h ∈ orderedBox n H,
      |(𝔼 l, mainBill h (g i m l) (J i m l)) - (𝔼 l, I i m l h)| ≤ 2*(n+2:ℝ)*(6*ε) := by
  simp_rw [← expect_sub_distrib]
  refine select_candidate allow _ hH (by positivity : 0 ≤ 6*ε) ?_ ?_ ?_
  · exact fun i m hm => concave_average _ (hc i m hm)
  · intro i m hm h hh
    rw [expect_sub_distrib]
    linarith [hu i m hm h hh]
  intro m hm
  exact (hr m hm).some.estimate

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.reflected_selection
