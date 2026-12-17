import ScalarFrameBlockPrice

namespace Erdos137.Scalar.Frame.Polar
open Finset Matrix NumberField Reverse Cold
open scoped Classical BigOperators
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {n : ℕ}

theorem front_shift (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.det ≠ 0) (W : ℝ) :
    ∃ ν : Fin n → ℝ,
      (∀ l, logNorm (Reverse.front A l) =
        ∑ i : Before n l, ν i.val) ∧
      (∀ l, logNorm (Reverse.front ((Real.exp W:ℂ) • A) l) =
        ∑ i : Before n l, (ν i.val + W)) := by
  obtain ⟨U,Q,ν,hl,hd,hp,he,hq,_⟩ := triangular_basis A ha
  refine ⟨fun i => Real.log (ν i), front_volume U A Q ν hl hd hp he hq,?_⟩
  have he' (i j) : (U * ((Real.exp W:ℂ) • A)) i j = ((ν i * Real.exp W:ℝ):ℂ) * Q i j := by
    rw [Matrix.mul_smul,Matrix.smul_apply,he,Complex.ofReal_mul,smul_eq_mul]
    ring
  intro l
  rw [front_volume _ _ _ (fun i => ν i * Real.exp W) hl hd
    (fun i => mul_pos (hp i) (Real.exp_pos _)) he' hq]
  exact sum_congr rfl fun i _ => by rw [Real.log_mul (hp _).ne' (Real.exp_ne_zero _), Real.log_exp]

theorem step_shift (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
    (ho : Function.Injective o) (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ)
    (hS : ∀ σ j, 0 < S σ j) (W : ℝ) (a : Option J) (σ : K →+* ℂ) :
    stepLog M o (fun σ j => Real.exp W * S σ j) a σ =
      stepLog M o S a σ + blockSize n a * W := by
  let key := pureKey I n o
  let e := arrange key
  let B := byRow M o
  have he : squareRows B e σ (fun j => Real.exp W * S σ j) =
      (Real.exp W:ℂ) • squareRows B e σ (S σ) := by
    ext i j
    simp only [squareRows,Matrix.smul_apply,mul_diagonal,smul_eq_mul,Complex.ofReal_mul]
    ring
  obtain ⟨ν,h₁,h₂⟩ := front_shift _ (square_ne B e σ (S σ) (hS σ) (byRow_unit M o)) W
  unfold stepLog prefixLog blockDepth
  rw [he,← prefix_block key (fun i => ν i + W) _ h₂ (o a+1),
    ← prefix_block key ν _ h₁ (o a+1),← block_count I n o ho a,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : key (e i) = o a + 1 <;> simp [key,e] at h ⊢ <;> simp [h]

end
end Erdos137.Scalar.Frame.Polar
