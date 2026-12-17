import ScalarFrameSchur
import ScalarFrameCold

namespace Erdos137.Scalar.Frame
open Matrix NumberField Finset Erdos137.Relative Erdos137.Up
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {I N M : Type} [Fintype I] [Fintype M] [Fintype N]
  [DecidableEq I] [DecidableEq N] [DecidableEq M]

theorem log_left (A : Matrix M M ℂ) (U : Matrix M N ℂ) (ha : A.det ≠ 0)
    (hu : (U*Uᴴ).det ≠ 0) :
    logNorm (A*U) = Real.log ‖A.det‖ + logNorm U := by
  rw [logNorm,logNorm,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A U,
    det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hu))
      (norm_ne_zero_iff.mpr ha),
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hu)]
  ring

def pricedTest (D : Matrix I I ℂ) (R : Matrix I N ℂ) (U : Matrix M N ℂ) :=
  (fromBlocks D 0 0 (1 : Matrix M M ℂ)) * testingRows R U

theorem priced_log (D : Matrix I I ℂ) (R : Matrix I N ℂ) (U : Matrix M N ℂ)
    (hd : D.det ≠ 0) (Q : Matrix N N ℂ) (h : (U*Q*Uᴴ).det ≠ 0) :
    logNorm (pricedTest D R U) - logNorm (D * diffRows R) = prefixLog U (1+Rᴴ*R) := by
  have hu := test_ne R U Q h
  have hs : (1+R*Rᴴ).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp (plus_unit R)).ne_zero
  have ht : (testingRows R U * (testingRows R U)ᴴ).det ≠ 0 := by
    rw [test_det]; exact mul_ne_zero hs hu
  have he : (diffRows R * (diffRows R)ᴴ).det ≠ 0 := by
    simpa [diffRows,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows] using hs
  have hm : (fromBlocks D 0 0 (1 : Matrix M M ℂ)).det = D.det := by
    rw [det_fromBlocks_zero₂₁,det_one,mul_one]
  rw [pricedTest,log_left _ _ (hm.symm ▸ hd) ht,hm,log_left D _ hd he,test_log R U hu]
  ring

section Actual
variable {E : Type} [Field E] [NumberField E]
    (v : InfinitePlace E) (b : I → ℝ) (R : I → N → E) (z : I → ℕ)
    (A : N → N → 𝓞 E) (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j))

def widths (N : Type) [DecidableEq N] (b : I → ℝ) : Matrix (GraphIndex I N) (GraphIndex I N) ℂ :=
  diagonal fun i => Real.exp (Sum.elim b (fun _ => 0) i)

theorem widths_det : (widths N b).det ≠ 0 := by
  rw [widths,det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Real.exp_ne_zero _

theorem diff_eq :
    widths N b * diffRows (weightedRows v b R z A hi) =
      fromCols (widths N b) (-Matrix.of fun i j => v.embedding (graphField R z A hi i j)) := by
  rw [diffRows,mul_fromCols,Matrix.mul_one,Matrix.mul_neg]
  congr 2
  ext i j
  rw [widths,diagonal_mul,weightedRows,Matrix.of_apply,Matrix.of_apply,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

def sweptLengths (s : PrefixSum (InfinitePlace E) N) :=
  ∑ j, s.coeff j *
    (logNorm (pricedTest (widths N b) (weightedRows (s.point j) b R z A hi) (s.row j)) -
      logNorm (widths N b * diffRows (weightedRows (s.point j) b R z A hi)))

theorem swept_eval (s : PrefixSum (InfinitePlace E) N)
    (Q : InfinitePlace E → Matrix N N ℂ) (hs : s.Good Q) :
    sweptLengths b R z A hi s = s.eval (fun v => rawGraph v b R z A) := by
  refine sum_congr rfl fun j _ => congrArg (s.coeff j * ·) ?_
  rw [priced_log _ _ _ (widths_det b) _ (hs j),weighted_gram]
end Actual
end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Matrix NumberField Finset Erdos137.Relative Erdos137.Up
open scoped Classical
noncomputable section
variable {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
    {u : E} (hu : u^2=3) (a : ℕ) (j : FinitePlace E → Fin 12)
    (n : ℕ) (o : Option J → ℕ) (b : J → ℝ) (R : J → Coordinates n J → E) (z : J → ℕ)
    (A : Coordinates n J → Coordinates n J → 𝓞 E)
    (hi : ∀ i l, IsIntegral ℤ ((z i:E)*R i l))

def measuredScale (s : GraphMetric E (Coordinates n J) J) : GraphScale J J where
  H := 0
  G := sweptLengths b R z A hi s.main
  scalarG i := sweptLengths b R z A hi (s.scalar i)
  flags := sweptLengths b R z A hi s.flags
  coeff i := Real.log (z i)

set_option maxHeartbeats 700000 in
theorem measured_eq :
    let s := scheduled hu a j n o
    measuredScale n b R z A hi s = s.scale (fun v => rawGraph v b R z A) z 1 := by
  intro s
  obtain ⟨hm,_,_,hs,hf,_,_⟩ := scheduled_fits hu a j n o
  have h1 := swept_eval b R z A hi s.main _ hm
  have h2 (i : J) := swept_eval b R z A hi (s.scalar i) _ (hs i).1
  have h3 := swept_eval b R z A hi s.flags _ hf
  simp only [measuredScale,h1,h2,h3,GraphMetric.scale,Nat.cast_one,Real.log_one]

theorem measured_pred (T : Profile) (f : J → Profile)
    {B : Option J → ℝ} (hb : B = budgetB (Module.finrank ℚ E) n T f)
    (W : ℝ) (h : Option J → ℝ) :
    let s := scheduled hu a j n o
    purePred n (Module.finrank ℚ E) (measuredScale n b R z A hi s) B W h =
      predict n (Module.finrank ℚ E) T f (s.scale (fun v => rawGraph v b R z A) z 1) W h := by
  intro s
  rw [pure_pred _ _ _ _ _ hb,measured_eq hu a j n o b R z A hi]

end
end Erdos137.Scalar.Frame
