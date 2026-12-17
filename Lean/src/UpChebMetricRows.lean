import PriceFlagGrid
import PricePace
import ScalarFrameStepAll
import UpFlagShare

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ} (f : Flag F)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E)

theorem hot_eq : Matrix.of (hotRows f Y) = fromBlocks 1 (-Matrix.of Y) 0
    (fromBlocks (Price.flagMatrix E f n) 0 0 1) := by
  ext (i|i|i) (j|j|j) <;> first | rfl | simp [hotRows,pureMatrix,Matrix.one_apply]

theorem hot_det : (Matrix.of (hotRows f Y)).det = 1 := by
  rw [hot_eq,det_fromBlocks_zero₂₁,det_one,one_mul,det_fromBlocks_zero₂₁,
    det_one,mul_one,Price.flagMatrix,rho_det,flag_unimod,one_pow]

theorem hot_unit : IsUnit (Matrix.of (hotRows f Y)) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [hot_det]; exact isUnit_one)

variable (n)
theorem weighted_sum_top (t : ℝ) :
    (∑ i, weightedTop f n t i) = ((n:ℝ)+1)*t := by
  simp only [weightedTop,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,← show ∀ i : Fin (n+1), centered n i.val = (i.val:ℝ)-n/2 from fun _ => rfl]
  rw [Fin.sum_univ_eq_sum_range (centered n),centered_sum,zero_mul,add_zero]
  push_cast
  rfl

def complexFlag (E : Type) [Field E] [Algebra F E] (f : Flag F) (σ : E →+* ℂ) :=
  (σ.comp (algebraMap (𝓞 E) E)).mapMatrix (Matrix.of (f.coeff E))

theorem complex_power (σ : E →+* ℂ) :
    (σ.comp (algebraMap (𝓞 E) E)).mapMatrix (Price.flagMatrix E f n) =
      rho n (complexFlag E f σ) :=
  rho_map n _ _

theorem complex_det (σ : E →+* ℂ) : (rho n (complexFlag E f σ)).det = 1 := by
  rw [rho_det,complexFlag,← RingHom.map_det,flag_unimod,map_one,one_pow]

variable {r : 𝓞 F} (hr : r^2=3) (a : ℕ) (q : E) (j : FinitePlace E → Fin 12)
  (hu : (algebraMap F E (r:F))^2=3)

theorem active (v : FinPlace E) (hv : v.resPrime.val^2 ∣ a) (w : InfinitePlace E) :
    complexFlag E (mixedFlag a r hr q j v) w.embedding = basisRows hu (j v.mathlib) w := by
  obtain ⟨h₀,h₁⟩ := mixedFlag_alpha a hr q j v hv hu
  obtain ⟨h₂,h₃⟩ := mixedFlag_beta a hr q j v hv hu
  ext i l
  fin_cases i <;> fin_cases l
  · exact congrArg w.embedding h₀
  · exact congrArg w.embedding h₁
  · exact congrArg w.embedding h₂
  · exact congrArg w.embedding h₃

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.hot_unit
#print axioms Erdos137.Price.D5.active
