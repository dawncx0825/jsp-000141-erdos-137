import UpTapGenerator
import PriceDenom
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

theorem change_basis {H : Matrix I I (𝓞 E)} {A : Matrix I I E} (P : Matrix I I E)
    {q : I → ℕ} (hP : ∀ i j, v.abv (P i j) ≤ exp ((q j:ℝ)*log v.resPrime.val))
    (d : I → E) (hd : ∀ j, v.abv (d j) = 1)
    (he : ∀ i j, conjugate σ H i j = d i * A i j) :
    ∃ R : Matrix I I E, P*A = R * conjugate σ H ∧
      ∀ i j, v.abv (R i j) ≤ exp ((q j:ℝ)*log v.resPrime.val) := by
  refine ⟨Matrix.of (fun i j => P i j / d j),?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    have hn : d k ≠ 0 := by
      intro h
      simpa [h] using hd k
    rw [Matrix.of_apply, he]
    field_simp
  · intro i j
    rw [Matrix.of_apply,map_div₀,hd,div_one]
    exact hP i j

theorem conjugate_one : conjugate σ (1 : Matrix I I (𝓞 E)) = 1 := by
  ext i j
  simp [conjugate,Matrix.one_apply]

theorem conjugate_rho (n : ℕ) (A : Matrix (Fin 2) (Fin 2) (𝓞 E)) :
    conjugate σ (rho n A) = rho n (conjugate σ A) :=
  rho_map n A (σ.toRingHom.comp (algebraMap (𝓞 E) E))

theorem mark_rows (g : Gal(E/F)) (z : Fin 2 → 𝓞 E) (q : E)
    (hq : (z 1:E) = (z 0:E)*q) (n : ℕ) (i j : Fin (n+1)) :
    conjugate σ (rho n (integralMark g z)) i j =
    σ (Relative.twist g (z 0)) ^ i.val * rho n !![1,σ (g.symm q);0,1] i j := by
  change σ _ = _
  rw [mark_clear g z n hq true i j,map_mul,map_pow]
  congr 1
  have he := rho_map n (markMatrix q (g,true)) σ.toRingHom
  have h : σ.toRingHom.mapMatrix (markMatrix q (g,true)) = !![1,σ (g.symm q);0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [markMatrix]
  rw [h] at he
  exact congrArg (fun A => A i j) he

end
end Erdos137.Taps
#print axioms Erdos137.Taps.change_basis
#print axioms Erdos137.Taps.mark_rows
