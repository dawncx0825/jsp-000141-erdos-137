import UpChebMetricRows

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]

variable {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

def firstLog (A : Matrix T T ℂ) (key : T → ℕ) (d : ℕ) :=
  let e := arrange key
  logNorm (Reverse.front (A.submatrix e e) (Polar.depth key e d))

def Tracks (A : Matrix T T ℂ) (key : T → ℕ) (ν : T → ℝ) : Prop :=
  ∀ d : ℕ, (∑ i, if key i < d then ν i else 0) = firstLog A key d

theorem tracks_of_front (A : Matrix T T ℂ) (key : T → ℕ)
    (ν : Fin (Fintype.card T) → ℝ)
    (h : ∀ l, logNorm (Reverse.front (A.submatrix (arrange key) (arrange key)) l) =
      ∑ i : Reverse.Before (Fintype.card T) l, ν i.val) :
    Tracks A key (fun i => ν ((arrange key).symm i)) := by
  intro d
  rw [firstLog,h,← Equiv.sum_comp (arrange key)
    (fun i => if key i < d then ν ((arrange key).symm i) else 0)]
  simp only [Equiv.symm_apply_apply,← sum_filter]
  exact sum_subtype (p:=fun i : Fin (Fintype.card T) =>
      i.val < Polar.depth key (arrange key) d)
    (univ.filter fun i => key (arrange key i) < d)
    (fun i => by rw [mem_filter,depth_iff key _ (arrange_mono key),and_iff_right (mem_univ _)]) ν

theorem firstLog_eq (A : Matrix T T ℂ) (key : T → ℕ) (d : ℕ)
    (f : U → T) (hf : Function.Injective f) (ht : ∀ j, key j < d ↔ j ∈ Set.range f) :
    firstLog A key d = logNorm (A.submatrix f id) :=
  sorted_prefix A _ key d f hf ht (fun _ _ => rfl)

theorem firstLog_star (A : Matrix T T ℂ) (key : T → ℕ) (d : ℕ) :
    firstLog (A.map (starRingEnd ℂ)) key d = firstLog A key d :=
  Polar.norm_star _

theorem tracked_sum {A : Matrix T T ℂ} {key : T → ℕ} {ν : T → ℝ} (h : Tracks A key ν)
    (d d' : ℕ) (hd : d ≤ d') :
    (∑ i, if d ≤ key i ∧ key i < d' then ν i else 0) =
      firstLog A key d' - firstLog A key d := by
  rw [← h d',← h d,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | ring

theorem log_unimod (A : Matrix U T ℂ) (M : Matrix U U ℂ) (hm : M.det = 1) :
    logNorm (M*A) = logNorm A := by
  rw [logNorm,logNorm,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M A,det_mul,
    det_mul,det_conjTranspose,hm,star_one,one_mul,mul_one]

def matrixAt (M : Matrix T T (𝓞 E)) (σ : E →+* ℂ) (s : T → ℝ) :=
  (σ.comp (algebraMap (𝓞 E) E)).mapMatrix M * diagonal (fun i => (s i:ℂ))

theorem matrixAt_star (M : Matrix T T (𝓞 E)) (σ : E →+* ℂ) (s : T → ℝ) :
    matrixAt M (star σ) s = (matrixAt M σ s).map (starRingEnd ℂ) := by
  ext i j
  simp only [matrixAt,mul_diagonal,Matrix.map_apply,map_mul,Complex.conj_ofReal]
  rfl

theorem matrixAt_eq (M : Matrix T T (𝓞 E)) (σ : E →+* ℂ) (s : T → ℝ)
    (e : Fin (Fintype.card T) ≃ T) :
    (matrixAt M σ s).submatrix e e = Cold.squareRows (M.submatrix e id) e σ s := by
  ext i j
  simp only [matrixAt,Cold.squareRows,submatrix_apply,mul_diagonal]
  rfl

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.tracks_of_front
