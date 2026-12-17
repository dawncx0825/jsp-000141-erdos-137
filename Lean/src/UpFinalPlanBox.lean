import UpFinalPlanSetup
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Explicit Polynomial-Cost Sphere Packing & `Pool.Kit` for Shrinking `ε_kit`

This module removes the black-box dependence on `exists_sphere_block` (`Width/Sphere.lean`)
for variable `ε > 0`, constructing:
1. `exp_nat_le_mul_pow_div_factorial`: `Real.exp n ≤ (2 * n + 3) * (n ^ n / n!)`.
2. `explicit_sphere_samples`: explicit `k_blk`, `C`, `T₀` with polynomial bounds in `ε⁻¹`
   and `L` satisfying `Nonempty (Shear.Samples K (m * (2 * k_blk)) B L (exp (sphereTerm K + ε)) C t)`
   for all `t ≥ T₀`, `m > 0`.
3. `explicit_pool_kit_eventually`: for fixed closed `T_kit` (`2 ≤ support T_kit`),
   constructs for all large `G` a split prime place `v_kit ∉ T_kit` with
   `log (v_kit.resPrime.val) = O(log G)`, `0 < d_kit` (`denom * d_kit ≤ batch G`),
   `0 < C_kit ≤ G ^ 6`, and `Pool.Kit T_kit v_kit (Bool × Cell X) Z₀ (batch G) d_kit C_kit ((G : ℝ) ^ (-2))`.
-/

namespace Erdos137.FinalPlanBox

open NumberField Module Matrix Filter MeasureTheory Finset Real
open scoped Topology Pointwise Kronecker BigOperators Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open OAI.NumberTheory.Transcendence.Arith
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.Relative
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.FinalPlanSetup

noncomputable section
set_option autoImplicit false

/-! ## Part 1: Elementary `exp n` Factorial Lower Bound -/

section FactorialBound

private theorem real_pow_div_factorial_le_mid {N : ℝ} (hN : 0 ≤ N) {k m : ℕ}
    (hm : (m : ℝ) ≤ N) (hkm : k ≤ m) :
    N ^ k / (k.factorial : ℝ) ≤ N ^ m / (m.factorial : ℝ) := by
  induction hkm with
  | refl => exact le_rfl
  | @step m hkm ih =>
    refine le_trans (ih (le_trans (by exact_mod_cast Nat.le_succ m) hm)) ?_
    have hpos : (0 : ℝ) < m + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_le_div_iff₀ hm_pos (mul_pos hpos hm_pos)]
    have hNn : 0 ≤ N ^ m * (m.factorial : ℝ) := by positivity
    calc N ^ m * (((m : ℝ) + 1) * (m.factorial : ℝ))
        = (N ^ m * (m.factorial : ℝ)) * ((m : ℝ) + 1) := by ring
      _ ≤ (N ^ m * (m.factorial : ℝ)) * N := mul_le_mul_of_nonneg_left hle hNn
      _ = N ^ m * N * (m.factorial : ℝ) := by ring

private theorem real_pow_div_factorial_le_double {N : ℝ} (hN : 0 ≤ N) {n k : ℕ}
    (hn : N ≤ (n : ℝ) + 1) (hnk : n ≤ k) :
    N ^ k / (k.factorial : ℝ) ≤ N ^ n / (n.factorial : ℝ) := by
  induction hnk with
  | refl => exact le_rfl
  | @step m hnm ih =>
    refine le_trans ?_ ih
    have hm_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    have hle : N ≤ (m : ℝ) + 1 := hn.trans hnm'
    have hmp1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_le_div_iff₀ (mul_pos hmp1 hm_pos) hm_pos]
    have hNn : 0 ≤ N ^ m * (m.factorial : ℝ) := by positivity
    calc N ^ m * N * (m.factorial : ℝ)
        = (N ^ m * (m.factorial : ℝ)) * N := by ring
      _ ≤ (N ^ m * (m.factorial : ℝ)) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hle hNn
      _ = N ^ m * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by ring

private theorem pow_div_factorial_tail_le (n m : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ) ≤
      ((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    simpa only [add_zero, pow_zero, mul_one] using
      real_pow_div_factorial_le_double (Nat.cast_nonneg n)
        (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (by omega : n ≤ 2 * n)
  | succ m ih =>
    rw [Nat.add_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfac_pos : (0 : ℝ) < ((2 * n + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hden_ge : 2 * (n : ℝ) ≤ ((2 * n + m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hratio : (n : ℝ) / ((2 * n + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    calc ((n : ℝ) ^ (2 * n + m) * (n : ℝ)) / (((2 * n + m + 1 : ℕ) : ℝ) * ((2 * n + m).factorial : ℝ))
        = ((n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) *
            ((n : ℝ) / ((2 * n + m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) :=
          mul_le_mul ih hratio (by positivity) (by positivity)
      _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring

theorem exp_nat_le_mul_pow_div_factorial (n : ℕ) :
    Real.exp (n : ℝ) ≤ (2 * (n : ℝ) + 3) * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero, Real.exp_zero, mul_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    norm_num
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hexp_eq : Real.exp (n : ℝ) = ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable (fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (n : ℝ)
  have hsplit := hsum.sum_add_tsum_nat_add (2 * n)
  rw [← hexp_eq] at hsplit
  have hhead : ∑ k ∈ Finset.range (2 * n), (n : ℝ) ^ k / (k.factorial : ℝ) ≤
      (2 * (n : ℝ)) * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    have hpt : ∀ k ∈ Finset.range (2 * n),
        (n : ℝ) ^ k / (k.factorial : ℝ) ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := fun k hk => by
      have hk_lt : k < 2 * n := Finset.mem_range.mp hk
      rcases le_or_gt k n with hkn | hkn
      · exact real_pow_div_factorial_le_mid (Nat.cast_nonneg n) le_rfl hkn
      · exact real_pow_div_factorial_le_double (Nat.cast_nonneg n) (by linarith) hkn.le
    calc ∑ k ∈ Finset.range (2 * n), (n : ℝ) ^ k / (k.factorial : ℝ)
        ≤ ∑ _k ∈ Finset.range (2 * n), (n : ℝ) ^ n / (n.factorial : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (2 * (n : ℝ)) * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  have hsum_tail : Summable (fun m : ℕ => (n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) := by
    have h1 := (summable_nat_add_iff (2 * n)).mpr hsum
    simpa only [add_comm] using h1
  have hsum_geom : Summable (fun m : ℕ => ((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have htail : ∑' m : ℕ, (n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ) ≤
      2 * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    calc ∑' m : ℕ, (n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)
        ≤ ∑' m : ℕ, ((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m :=
          hsum_tail.tsum_le_tsum (fun m => pow_div_factorial_tail_le n m hn1) hsum_geom
      _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
          tsum_mul_left
      _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * 2 := by rw [tsum_geometric_two]
      _ = 2 * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by ring
  have htail_comm : ∑' m : ℕ, (n : ℝ) ^ (m + 2 * n) / ((m + 2 * n).factorial : ℝ) =
      ∑' m : ℕ, (n : ℝ) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ) := by
    refine tsum_congr fun m => by rw [add_comm m (2 * n)]
  have hnonneg : 0 ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by positivity
  linarith only [hsplit, hhead, htail, htail_comm, hnonneg]

theorem normalizedVol_lower (ε : ℝ) (n : ℕ) (_hε : 0 ≤ ε) :
    Real.exp (2 * ε * (n : ℝ)) / (2 * (n : ℝ) + 3) ≤
      (Real.exp (2 * ε - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
  have hden : 0 < 2 * (n : ℝ) + 3 := by positivity
  have h1 := exp_nat_le_mul_pow_div_factorial n
  have h2 : Real.exp (2 * ε * (n : ℝ)) = Real.exp ((2 * ε - 1) * (n : ℝ)) * Real.exp (n : ℝ) := by
    rw [← Real.exp_add]
    congr 1; ring
  have h3 : Real.exp ((2 * ε - 1) * (n : ℝ)) = Real.exp (2 * ε - 1) ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [div_le_iff₀ hden, mul_pow, ← h3]
  calc Real.exp (2 * ε * (n : ℝ))
      = Real.exp ((2 * ε - 1) * (n : ℝ)) * Real.exp (n : ℝ) := h2
    _ ≤ Real.exp ((2 * ε - 1) * (n : ℝ)) * ((2 * (n : ℝ) + 3) * ((n : ℝ) ^ n / (n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp ((2 * ε - 1) * (n : ℝ)) * (n : ℝ) ^ n / (n.factorial : ℝ)) * (2 * (n : ℝ) + 3) := by
        ring

end FactorialBound

/-! ## Part 2: Explicit Lattice-Point Sphere Samples -/

section ExplicitSphere

open scoped ComplexConjugate

private def foldC (z : ℂ) : ℝ := z.re + z.im

private theorem foldC_pair (z w : ℂ) :
    ((foldC z * foldC w : ℝ) : ℂ) + ((foldC (conj z) * foldC (conj w) : ℝ) : ℂ) =
      conj z * w + conj (conj z) * conj w := by
  apply Complex.ext <;> simp [foldC] <;> ring

private theorem sum_foldC {K : Type} [Field K] [NumberField K] (x y : K) :
    ((∑ σ : K →+* ℂ, foldC (σ x) * foldC (σ y) : ℝ) : ℂ) =
      ∑ σ : K →+* ℂ, conj (σ x) * σ y := by
  let e := (ComplexEmbedding.involutive_conjugate K).toPerm
  let f (σ : K →+* ℂ) := ((foldC (σ x) * foldC (σ y) : ℝ) : ℂ)
  let g (σ : K →+* ℂ) := conj (σ x) * σ y
  rw [Complex.ofReal_sum]
  have h : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
    Finset.sum_congr rfl fun σ _ => foldC_pair (σ x) (σ y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

private theorem sum_foldC_sq {K : Type} [Field K] [NumberField K] (x : K) :
    ∑ σ : K →+* ℂ, foldC (σ x) ^ 2 = ∑ σ : K →+* ℂ, ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_foldC x x

private def sphereBase (K : Type) [Field K] [NumberField K] :
    Basis (K →+* ℂ) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm

private theorem sphereBase_apply (K : Type) [Field K] [NumberField K] (i σ : K →+* ℂ) :
    basisMatrix K i σ = σ (sphereBase K i) := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    sphereBase, Basis.reindex_apply]
  rfl

private def rMat (K : Type) [Field K] [NumberField K] : Matrix (K →+* ℂ) (K →+* ℂ) ℝ :=
  of fun σ i => foldC (σ (sphereBase K i))

private theorem rMat_gram (K : Type) [Field K] [NumberField K] :
    Complex.ofRealHom.mapMatrix ((rMat K)ᵀ * rMat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, mul_apply,
    conjTranspose_apply, transpose_apply, sphereBase_apply]
  exact sum_foldC ((sphereBase K i : 𝓞 K) : K) ((sphereBase K j : 𝓞 K) : K)

private theorem rMat_det (K : Type) [Field K] [NumberField K] :
    |(rMat K).det| ^ 2 = |(discr K : ℝ)| := by
  have h := congrArg (fun A => ‖det A‖) (rMat_gram K)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

private theorem rMat_det_ne_zero (K : Type) [Field K] [NumberField K] :
    (rMat K).det ≠ 0 := by
  have hpos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  intro hz
  have hsq := rMat_det K
  rw [hz, abs_zero, zero_pow two_ne_zero] at hsq
  linarith

private theorem rMat_mulVec (K : Type) [Field K] [NumberField K] (a : (K →+* ℂ) → ℤ)
    (σ : K →+* ℂ) :
    (rMat K *ᵥ fun i => (a i : ℝ)) σ = foldC (σ ((sphereBase K).equivFun.symm a)) := by
  let f := ((Complex.reAddGroupHom + Complex.imAddGroupHom).comp
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom)
  change ∑ i, f (sphereBase K i) * (a i : ℝ) = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]

private def packVec (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (Fin n × (K →+* ℂ) → ℤ) ↪ (Fin n → 𝓞 K) where
  toFun a i := (sphereBase K).equivFun.symm (fun j => a (i, j))
  inj' _ _ h := funext fun (i, j) =>
    congrFun ((sphereBase K).equivFun.symm.injective (congrFun h i)) j

private def blockMat (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Matrix (Fin n × (K →+* ℂ)) (Fin n × (K →+* ℂ)) ℝ :=
  1 ⊗ₖ rMat K

private theorem blockMat_det (K : Type) [Field K] [NumberField K] (k : ℕ) :
    |(blockMat K (2 * k)).det| = |(discr K : ℝ)| ^ k := by
  rw [blockMat, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin,
    pow_mul, rMat_det]

private theorem blockMat_det_ne_zero (K : Type) [Field K] [NumberField K] (k : ℕ) :
    (blockMat K (2 * k)).det ≠ 0 := by
  intro hz
  have h1 := blockMat_det K k
  rw [hz, abs_zero] at h1
  have hpos : (0 : ℝ) < |(discr K : ℝ)| ^ k :=
    pow_pos (abs_pos.mpr (by exact_mod_cast discr_ne_zero K)) _
  linarith

private theorem blockMat_mulVec (K : Type) [Field K] [NumberField K] {n : ℕ}
    (a : Fin n × (K →+* ℂ) → ℤ) (i : Fin n) (σ : K →+* ℂ) :
    (blockMat K n *ᵥ fun j => (a j : ℝ)) (i, σ) = foldC (σ (packVec K n a i)) := by
  refine Eq.trans ?_ (rMat_mulVec K (fun j => a (i, j)) σ)
  simp [blockMat, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

private theorem ms_packVec (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (a : Fin n × (K →+* ℂ) → ℤ) :
    ms (packVec K n a) =
      (∑ i, ((blockMat K n *ᵥ fun j => (a j : ℝ)) i) ^ 2) / (n * Module.finrank ℚ K) := by
  rw [ms_eq_sum, Fintype.sum_prod_type]
  simp only [blockMat_mulVec, sum_foldC_sq]

private theorem volume_ellipsoid_explicit {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) {k : ℕ} (hk : Fintype.card ι = 2 * k)
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r))) =
        |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial)) := by
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι)
      (finrank_euclideanSpace.trans hk),
    finrank_euclideanSpace, hk,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

private def rMatNorm (K : Type) [Field K] [NumberField K] : ℝ :=
  √(∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2) + 1

private def rMatInvNorm (K : Type) [Field K] [NumberField K] : ℝ :=
  √(∑ i : K →+* ℂ, ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i σ) ^ 2) + 1

private theorem one_le_rMatNorm (K : Type) [Field K] [NumberField K] : 1 ≤ rMatNorm K :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

private theorem one_le_rMatInvNorm (K : Type) [Field K] [NumberField K] : 1 ≤ rMatInvNorm K :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

private theorem blockMat_unitCube_norm_sq_le (K : Type) [Field K] [NumberField K] (k : ℕ)
    (x : Fin (2 * k) × (K →+* ℂ) → ℝ) (hx : ∀ p, x p ∈ Set.Ico (0 : ℝ) 1) :
    ∑ p, ((blockMat K (2 * k) *ᵥ x) p) ^ 2 ≤
      ((2 * k : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * (rMatNorm K) ^ 2 := by
  have heK : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := Embeddings.card K ℂ
  have hMR : √(∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2) ≤ rMatNorm K := by
    unfold rMatNorm; linarith
  have hMR_sq : ∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2 ≤ (rMatNorm K) ^ 2 := by
    have hnn : 0 ≤ ∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2 :=
      Finset.sum_nonneg (s := Finset.univ) fun σ _ =>
        Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (rMat K σ j)
    have h1 := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2)]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin (2 * k), ∑ σ : K →+* ℂ, ((blockMat K (2 * k) *ᵥ x) (a, σ)) ^ 2
      = ∑ a : Fin (2 * k), ∑ σ : K →+* ℂ, (∑ j : K →+* ℂ, rMat K σ j * x (a, j)) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
          simp [blockMat, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    _ ≤ ∑ a : Fin (2 * k), ∑ σ : K →+* ℂ,
          (∑ j : K →+* ℂ, (rMat K σ j) ^ 2) * (∑ j : K →+* ℂ, (x (a, j)) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun σ _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => rMat K σ j) (fun j => x (a, j))
    _ ≤ ∑ _a : Fin (2 * k), (rMatNorm K) ^ 2 * (Module.finrank ℚ K : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hx_sq : ∑ j : K →+* ℂ, (x (a, j)) ^ 2 ≤ (Module.finrank ℚ K : ℝ) := by
            calc ∑ j : K →+* ℂ, (x (a, j)) ^ 2
                ≤ ∑ _j : K →+* ℂ, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                    have h0 : 0 ≤ x (a, j) := (hx (a, j)).1
                    have h1 : x (a, j) ≤ 1 := (hx (a, j)).2.le
                    nlinarith
              _ = (Module.finrank ℚ K : ℝ) := by rw [Finset.sum_const, Finset.card_univ, heK, nsmul_eq_mul, mul_one]
          calc ∑ σ : K →+* ℂ, (∑ j : K →+* ℂ, (rMat K σ j) ^ 2) * (∑ j : K →+* ℂ, (x (a, j)) ^ 2)
              ≤ ∑ σ : K →+* ℂ, (∑ j : K →+* ℂ, (rMat K σ j) ^ 2) * (Module.finrank ℚ K : ℝ) :=
                Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left hx_sq
                  (Finset.sum_nonneg fun j _ => sq_nonneg _)
            _ = (∑ σ : K →+* ℂ, ∑ j : K →+* ℂ, (rMat K σ j) ^ 2) * (Module.finrank ℚ K : ℝ) := by
                rw [← Finset.sum_mul]
            _ ≤ (rMatNorm K) ^ 2 * (Module.finrank ℚ K : ℝ) :=
                mul_le_mul_of_nonneg_right hMR_sq (Nat.cast_nonneg _)
    _ = ((2 * k : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * (rMatNorm K) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem blockMat_inv_entry_le (K : Type) [Field K] [NumberField K] (k : ℕ)
    (u : Fin (2 * k) × (K →+* ℂ) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∑ p, ((blockMat K (2 * k) *ᵥ u) p) ^ 2 ≤ r ^ 2)
    (p : Fin (2 * k) × (K →+* ℂ)) :
    |u p| ≤ rMatInvNorm K * r := by
  have hdet : IsUnit (rMat K).det := (rMat_det_ne_zero K).isUnit
  have hinv_mul : (rMat K)⁻¹ * rMat K = 1 := Matrix.nonsing_inv_mul _ hdet
  rcases p with ⟨a, i⟩
  let y := fun σ : K →+* ℂ => (blockMat K (2 * k) *ᵥ u) (a, σ)
  have hy_eq : u (a, i) = ∑ σ : K →+* ℂ, (rMat K)⁻¹ i σ * y σ := by
    have hmul : ∀ σ, y σ = ∑ j : K →+* ℂ, rMat K σ j * u (a, j) := fun σ => by
      simp [y, blockMat, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    simp_rw [hmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    calc ∑ j : K →+* ℂ, ∑ σ : K →+* ℂ, (rMat K)⁻¹ i σ * (rMat K σ j * u (a, j))
        = ∑ j : K →+* ℂ, ((∑ σ : K →+* ℂ, (rMat K)⁻¹ i σ * rMat K σ j) * u (a, j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ = ∑ j : K →+* ℂ, ((if i = j then (1 : ℝ) else 0) * u (a, j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h := congrArg (fun M : Matrix (K →+* ℂ) (K →+* ℂ) ℝ => M i j) hinv_mul
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          rw [h]
      _ = u (a, i) := by simp
  have hy_sq : ∑ σ : K →+* ℂ, (y σ) ^ 2 ≤ r ^ 2 := by
    have h1 : ∑ σ : K →+* ℂ, (y σ) ^ 2 ≤ ∑ p, ((blockMat K (2 * k) *ᵥ u) p) ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun a' => ∑ σ : K →+* ℂ, ((blockMat K (2 * k) *ᵥ u) (a', σ)) ^ 2)
        (fun a' _ => Finset.sum_nonneg fun σ _ => sq_nonneg _) (Finset.mem_univ a)
    exact h1.trans hu
  have hMinv_sq : ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i σ) ^ 2 ≤ (rMatInvNorm K) ^ 2 := by
    have h1 : ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i σ) ^ 2 ≤
        ∑ i' : K →+* ℂ, ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i' σ) ^ 2 :=
      Finset.single_le_sum (f := fun i' => ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i' σ) ^ 2)
        (fun i' _ => Finset.sum_nonneg fun σ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i' : K →+* ℂ, ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i' σ) ^ 2 ≤ (rMatInvNorm K) ^ 2 := by
      have hnn : 0 ≤ ∑ i' : K →+* ℂ, ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i' σ) ^ 2 :=
        Finset.sum_nonneg (s := Finset.univ) fun i' _ =>
          Finset.sum_nonneg (s := Finset.univ) fun σ _ => sq_nonneg ((rMat K)⁻¹ i' σ)
      have hs := Real.sq_sqrt hnn
      have hn : 0 ≤ √(∑ i' : K →+* ℂ, ∑ σ : K →+* ℂ, ((rMat K)⁻¹ i' σ) ^ 2) := Real.sqrt_nonneg _
      unfold rMatInvNorm
      nlinarith
    exact h1.trans h2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun σ => (rMat K)⁻¹ i σ) y
  rw [← hy_eq] at hcs
  have hsq : |u (a, i)| ^ 2 ≤ (rMatInvNorm K * r) ^ 2 := by
    rw [sq_abs]
    calc (u (a, i)) ^ 2
        ≤ (∑ σ : K →+* ℂ, ((rMat K)⁻¹ i σ) ^ 2) * (∑ σ : K →+* ℂ, (y σ) ^ 2) := hcs
      _ ≤ (rMatInvNorm K) ^ 2 * r ^ 2 :=
          mul_le_mul hMinv_sq hy_sq (Finset.sum_nonneg fun σ _ => sq_nonneg _) (sq_nonneg _)
      _ = (rMatInvNorm K * r) ^ 2 := by ring
  have hpos : 0 ≤ rMatInvNorm K * r := mul_nonneg (zero_le_one.trans (one_le_rMatInvNorm K)) hr
  nlinarith [abs_nonneg (u (a, i))]

private lemma explicit_sphere_vol_lower (K : Type) [Field K] [NumberField K]
    {ε L t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (ht : 0 < t) :
    let eK : ℕ := Module.finrank ℚ K
    let k : ℕ := Nat.ceil (40 * (L + 1) / (ε ^ 2 * (eK : ℝ))) + 1
    let n : ℕ := k * eK
    let r_in : ℝ := t * Real.exp (sphereTerm K + ε / 2) * √(2 * (n : ℝ))
    L * (t ^ (2 * eK)) ^ k <
      |(discr K : ℝ)| ^ (-((k : ℤ))) * (r_in ^ (2 * n) * (π ^ n / (n.factorial : ℝ))) := by
  intro eK k n r_in
  have hk_pos : 0 < k := Nat.succ_pos _
  have heK_pos : 0 < eK := Module.finrank_pos
  have heK_real : (0 : ℝ) < (eK : ℝ) := by exact_mod_cast heK_pos
  have hdiscr_pos : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hdiscr_eq : |(discr K : ℝ)| ^ k =
      Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ n := by
    have he : (eK : ℝ) ≠ 0 := heK_real.ne'
    dsimp [n]
    rw [mul_comm k eK, pow_mul, ← Real.exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant,
      mul_div_cancel₀ _ he, Real.exp_log hdiscr_pos]
  have hr_in_eq : r_in = t * (Real.exp (sphereTerm K + ε / 2) * √(2 * (n : ℝ))) := by
    dsimp [r_in]; ring
  have hpow_t : t ^ (2 * n) = (t ^ (2 * eK)) ^ k := by
    dsimp [n]; rw [← pow_mul]; congr 1; ring
  have hexp_s : ((Real.exp (sphereTerm K + ε / 2) * √(2 * (n : ℝ))) ^ (2 * n)) =
      (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
        Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ)) / (2 * π)) ^ n := by
    rw [mul_pow, pow_mul (√(2 * (n : ℝ))) 2 n, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul,
      show ((2 * n : ℕ) : ℝ) * (sphereTerm K + ε / 2) =
        (n : ℝ) * (OAI.NumberTheory.ABC.logRootDiscriminant K + (2 * (ε / 2) - 1) -
          Real.log (2 * π)) by
        rw [sphereTerm, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
        push_cast; ring,
      Real.exp_nat_mul, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity),
      mul_div_right_comm, ← mul_pow]
    congr 1; ring
  have h_vol_id : |(discr K : ℝ)| ^ (-((k : ℤ))) * (r_in ^ (2 * n) * (π ^ n / (n.factorial : ℝ))) =
      (t ^ (2 * eK)) ^ k *
        ((Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ)) := by
    rw [_root_.zpow_neg, zpow_natCast, hdiscr_eq, hr_in_eq, mul_pow, hpow_t, hexp_s]
    have hne1 : Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ≠ 0 := Real.exp_ne_zero _
    have hne2 : (2 * π) ≠ 0 := by positivity
    have hfrac : (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ n)⁻¹ *
        ((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
          Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ)) / (2 * π)) ^ n * (π ^ n / (n.factorial : ℝ))) =
        (Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
      have hdiv_pow : (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
            Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ)) / (2 * π)) ^ n =
          (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
            Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ))) ^ n / (2 * π) ^ n := div_pow _ _ n
      rw [hdiv_pow]
      calc (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ n)⁻¹ *
            ((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
              Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ))) ^ n / (2 * π) ^ n * (π ^ n / (n.factorial : ℝ)))
          = (((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K))⁻¹ ^ n *
              (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
                Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ))) ^ n) * π ^ n / (2 * π) ^ n) /
              (n.factorial : ℝ) := by
            rw [inv_pow]; ring
        _ = ((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K))⁻¹ *
              (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
                Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ))) * π / (2 * π)) ^ n / (n.factorial : ℝ) := by
            rw [← mul_pow, ← mul_pow, div_pow]
        _ = (Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
            congr 2; field_simp [hne1, hne2]
    calc (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ n)⁻¹ *
          ((t ^ (2 * eK)) ^ k *
            (Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
              Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ)) / (2 * π)) ^ n *
            (π ^ n / (n.factorial : ℝ)))
        = (t ^ (2 * eK)) ^ k * ((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ n)⁻¹ *
            ((Real.exp (OAI.NumberTheory.ABC.logRootDiscriminant K) *
              Real.exp (2 * (ε / 2) - 1) * (2 * (n : ℝ)) / (2 * π)) ^ n *
              (π ^ n / (n.factorial : ℝ)))) := by ring
      _ = (t ^ (2 * eK)) ^ k * ((Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ)) := by
            rw [hfrac]
  have hn_ge_two : 2 ≤ n := by
    have hk_ge_two : 2 ≤ k := by
      have hpos_ceil : 0 < 40 * (L + 1) / (ε ^ 2 * (eK : ℝ)) := by positivity
      have hc1 : 1 ≤ Nat.ceil (40 * (L + 1) / (ε ^ 2 * (eK : ℝ))) :=
        Nat.ceil_pos.mpr hpos_ceil
      dsimp [k]; omega
    exact le_trans hk_ge_two (Nat.le_mul_of_pos_right k heK_pos)
  have hk_real : 40 * (L + 1) / (ε ^ 2 * (eK : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hn_ge_real : 40 * (L + 1) / (ε ^ 2) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hk_real heK_real.le
    have h2 : 40 * (L + 1) / (ε ^ 2 * (eK : ℝ)) * (eK : ℝ) = 40 * (L + 1) / (ε ^ 2) := by
      field_simp [heK_real.ne']
    rw [h2] at h1
    exact h1.trans_eq (by dsimp [n]; push_cast; rfl)
  have hx_ge : 40 * (L + 1) / ε ≤ ε * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hn_ge_real hε.le
    have h2 : ε * (40 * (L + 1) / (ε ^ 2)) = 40 * (L + 1) / ε := by
      field_simp [hε.ne']
    linarith
  have hx_nn : 0 ≤ ε * (n : ℝ) := by positivity
  have hexp_ge_cubic : (ε * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (ε * (n : ℝ)) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (ε * (n : ℝ)) hx_nn 3
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn_ge_two)
  have hL_lt_exp : L * (2 * (n : ℝ) + 3) < Real.exp (ε * (n : ℝ)) := by
    have h2n3 : 2 * (n : ℝ) + 3 < 5 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_two
      linarith
    have h1 : L * (2 * (n : ℝ) + 3) < (L + 1) * (5 * (n : ℝ)) := by
      have h1a : L * (2 * (n : ℝ) + 3) ≤ L * (5 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h2n3.le hL
      have h1b : L * (5 * (n : ℝ)) < (L + 1) * (5 * (n : ℝ)) := by nlinarith
      exact h1a.trans_lt h1b
    have h2 : (L + 1) * (5 * (n : ℝ)) ≤ (ε * (n : ℝ)) ^ 3 / 6 := by
      have hsq : (40 * (L + 1) / ε) ^ 2 ≤ (ε * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx_ge 2
      have h1600 : ε * (40 * (L + 1) / ε) ^ 2 = 1600 * (L + 1) ^ 2 / ε := by
        field_simp [hε.ne']
        norm_num
      have h30 : 30 * (L + 1) ≤ ε * (ε * (n : ℝ)) ^ 2 := by
        have hstep : 30 * (L + 1) ≤ ε * (40 * (L + 1) / ε) ^ 2 := by
          have hL1 : 1 ≤ L + 1 := by linarith
          rw [h1600, le_div_iff₀ hε]
          have h_Lsq : (L + 1) ≤ (L + 1) ^ 2 := by nlinarith
          have h_e : 30 * (L + 1) * ε ≤ 30 * (L + 1) * 1 := by nlinarith
          nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_left hsq hε.le)
      have hmul := mul_le_mul_of_nonneg_right h30 hn_pos_real.le
      have hcube : ε * (ε * (n : ℝ)) ^ 2 * (n : ℝ) = (ε * (n : ℝ)) ^ 3 := by ring
      rw [hcube] at hmul
      linarith
    exact (h1.trans_le h2).trans_le hexp_ge_cubic
  have hnorm_ge : Real.exp (ε * (n : ℝ)) / (2 * (n : ℝ) + 3) ≤
      (Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
    simpa [two_mul] using normalizedVol_lower (ε / 2) n (by positivity)
  have hL_lt_norm : L < (Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
    have hden : 0 < 2 * (n : ℝ) + 3 := by positivity
    exact ((lt_div_iff₀ hden).mpr hL_lt_exp).trans_le hnorm_ge
  have hpow_pos : 0 < (t ^ (2 * eK)) ^ k := by positivity
  rw [h_vol_id]
  calc L * (t ^ (2 * eK)) ^ k
      = (t ^ (2 * eK)) ^ k * L := mul_comm _ _
    _ < (t ^ (2 * eK)) ^ k * ((Real.exp (2 * (ε / 2) - 1) * (n : ℝ)) ^ n / (n.factorial : ℝ)) :=
        mul_lt_mul_of_pos_left hL_lt_norm hpow_pos

theorem explicit_sphere_block (K : Type) [Field K] [NumberField K]
    {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) :
    let eK : ℕ := Module.finrank ℚ K
    let k : ℕ := Nat.ceil (40 * (L + 1) / (ε ^ 2 * (eK : ℝ))) + 1
    let T₀ : ℝ := 4 * rMatNorm K / (Real.exp (sphereTerm K) * ε) + 1
    0 < k ∧
    ∀ t : ℝ, T₀ ≤ t →
      ∃ S : Finset (Fin (2 * k) → 𝓞 K),
        L * (t ^ (2 * eK)) ^ k < S.card ∧
          ∀ x ∈ S, ms x ≤ (t * Real.exp (sphereTerm K + ε)) ^ 2 := by
  intro eK k T₀
  have hk_pos : 0 < k := Nat.succ_pos _
  have heK_pos : 0 < eK := Module.finrank_pos
  have heK_real : (0 : ℝ) < (eK : ℝ) := by exact_mod_cast heK_pos
  refine ⟨hk_pos, fun t ht => ?_⟩
  let ι := Fin (2 * k) × (K →+* ℂ)
  have hcard_eK : Fintype.card (K →+* ℂ) = eK := Embeddings.card K ℂ
  have hι_card : Fintype.card ι = 2 * (k * eK) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_eK, mul_assoc]
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (hι_card.symm ▸ by positivity)
  have ht_pos : 0 < t := lt_of_lt_of_le (by unfold T₀; have := one_le_rMatNorm K; positivity) ht
  let n : ℕ := k * eK
  let dim : ℝ := ((2 * k : ℕ) : ℝ) * (eK : ℝ)
  have hdim_eq : dim = 2 * (n : ℝ) := by
    dsimp [dim, n]; push_cast; ring
  have hdim_pos : 0 < dim := by dsimp [dim]; positivity
  let r : ℝ := t * Real.exp (sphereTerm K + ε) * √dim
  let r_in : ℝ := t * Real.exp (sphereTerm K + ε / 2) * √dim
  let shift : ℝ := √dim * rMatNorm K
  have hr_nn : 0 ≤ r := by positivity
  have hr_in_nn : 0 ≤ r_in := by positivity
  have hshift_nn : 0 ≤ shift := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_rMatNorm K))
  have hshift_le : shift ≤ t * Real.exp (sphereTerm K + ε / 2) * (Real.exp (ε / 2) - 1) * √dim := by
    have hexp_half : ε / 2 ≤ Real.exp (ε / 2) - 1 := by
      linarith [Real.add_one_le_exp (ε / 2)]
    have h1 : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by positivity)
    have hT1 : 4 * rMatNorm K / (Real.exp (sphereTerm K) * ε) ≤ t := by
      unfold T₀ at ht; linarith
    have h2 : 2 * rMatNorm K ≤ t * Real.exp (sphereTerm K) * (ε / 2) := by
      have hdiv := (div_le_iff₀ (by positivity : 0 < Real.exp (sphereTerm K) * ε)).mp hT1
      nlinarith
    have h3 : rMatNorm K ≤ t * Real.exp (sphereTerm K + ε / 2) * (ε / 2) := by
      calc rMatNorm K ≤ 2 * rMatNorm K := by linarith [one_le_rMatNorm K]
        _ ≤ t * Real.exp (sphereTerm K) * (ε / 2) := h2
        _ ≤ t * (Real.exp (sphereTerm K) * Real.exp (ε / 2)) * (ε / 2) := by
            gcongr
            exact le_mul_of_one_le_right (Real.exp_pos _).le h1
        _ = t * Real.exp (sphereTerm K + ε / 2) * (ε / 2) := by
            rw [Real.exp_add]
    calc shift = √dim * rMatNorm K := rfl
      _ ≤ √dim * (t * Real.exp (sphereTerm K + ε / 2) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ ≤ √dim * (t * Real.exp (sphereTerm K + ε / 2) * (Real.exp (ε / 2) - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_half (mul_nonneg ht_pos.le (Real.exp_pos _).le))
            (Real.sqrt_nonneg _)
      _ = t * Real.exp (sphereTerm K + ε / 2) * (Real.exp (ε / 2) - 1) * √dim := by ring
  have hr_sum : r_in + shift ≤ r := by
    have hr1 : r_in + shift ≤ r_in + t * Real.exp (sphereTerm K + ε / 2) * (Real.exp (ε / 2) - 1) * √dim :=
      add_le_add le_rfl hshift_le
    calc r_in + shift
        ≤ t * Real.exp (sphereTerm K + ε / 2) * √dim +
            t * Real.exp (sphereTerm K + ε / 2) * (Real.exp (ε / 2) - 1) * √dim := hr1
      _ = t * (Real.exp (sphereTerm K + ε / 2) * Real.exp (ε / 2)) * √dim := by ring
      _ = r := by
          dsimp [r]
          rw [← Real.exp_add]
          congr 2
          ring_nf
  let M := blockMat K (2 * k)
  let R_box : ℤ := (Nat.ceil (rMatInvNorm K * r) : ℤ) + 1
  let T_box : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (-R_box) R_box
  let S₀ : Finset (ι → ℤ) :=
    T_box.filter fun a => ∑ p, ((M *ᵥ fun j => (a j : ℝ)) p) ^ 2 ≤ r ^ 2
  let E_in : Set (ι → ℝ) :=
    (toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ ι) r_in))
  let cube : (ι → ℤ) → Set (ι → ℝ) := fun a =>
    (fun p => (a p : ℝ)) +ᵥ Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)
  have hcover : E_in ⊆ ⋃ a ∈ S₀, cube a := by
    intro v hv
    have hv_ball : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ r_in := by
      simpa [E_in, Metric.mem_closedBall, dist_zero_right] using hv
    have hv_sq : ∑ p, ((M *ᵥ v) p) ^ 2 ≤ r_in ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M *ᵥ v))
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      change ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = ∑ i, ((M *ᵥ v) i) ^ 2 at hsq
      rw [← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hv_ball 2
    let a : ι → ℤ := fun p => ⌊v p⌋
    let w : ι → ℝ := fun p => v p - (a p : ℝ)
    have hw_ico : ∀ p, w p ∈ Set.Ico (0 : ℝ) 1 := fun p => by
      have hf : w p = Int.fract (v p) := rfl
      rw [hf]
      exact ⟨Int.fract_nonneg (v p), Int.fract_lt_one (v p)⟩
    have hv_eq : v = (fun p => (a p : ℝ)) +ᵥ w := by
      ext p; simp [w, vadd_eq_add]
    have ha_eq : (fun j => (a j : ℝ)) = v - w := by
      ext p; simp [w]
    have hw_sq : ∑ p, ((M *ᵥ w) p) ^ 2 ≤ shift ^ 2 := by
      calc ∑ p, ((M *ᵥ w) p) ^ 2
          ≤ dim * (rMatNorm K) ^ 2 := blockMat_unitCube_norm_sq_le K k w hw_ico
        _ = (√dim * rMatNorm K) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hdim_pos.le]
        _ = shift ^ 2 := rfl
    have hz₂ : ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ shift := by
      apply le_of_sq_le_sq _ hshift_nn
      have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M *ᵥ w))
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      change ‖WithLp.toLp 2 (M *ᵥ w)‖ ^ 2 = ∑ i, ((M *ᵥ w) i) ^ 2 at hsq
      rwa [hsq]
    have hMa : M *ᵥ (fun j => (a j : ℝ)) = M *ᵥ v - M *ᵥ w := by
      rw [ha_eq, mulVec_sub]
    have hMa_norm : ‖WithLp.toLp 2 (M *ᵥ fun j => (a j : ℝ))‖ ≤ r := by
      have hsub : WithLp.toLp 2 (M *ᵥ fun j => (a j : ℝ)) =
          WithLp.toLp 2 (M *ᵥ v) - WithLp.toLp 2 (M *ᵥ w) := by
        rw [hMa]; rfl
      rw [hsub]
      exact (norm_sub_le _ _).trans ((add_le_add hv_ball hz₂).trans hr_sum)
    have hMa_sq : ∑ p, ((M *ᵥ fun j => (a j : ℝ)) p) ^ 2 ≤ r ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M *ᵥ fun j => (a j : ℝ)))
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      change ‖WithLp.toLp 2 (M *ᵥ fun j => (a j : ℝ))‖ ^ 2 =
        ∑ i, ((M *ᵥ fun j => (a j : ℝ)) i) ^ 2 at hsq
      rw [← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hMa_norm 2
    have ha_T : a ∈ T_box := by
      rw [Fintype.mem_piFinset]
      intro p
      have hbd := blockMat_inv_entry_le K k (fun j => (a j : ℝ)) hr_nn hMa_sq p
      have hceil : rMatInvNorm K * r ≤ (Nat.ceil (rMatInvNorm K * r) : ℝ) := Nat.le_ceil _
      have habs : |(a p : ℝ)| ≤ (R_box : ℝ) := by
        have : (R_box : ℝ) = (Nat.ceil (rMatInvNorm K * r) : ℝ) + 1 := by
          dsimp [R_box]; push_cast; rfl
        linarith [hbd, hceil]
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    have ha_S : a ∈ S₀ := Finset.mem_filter.mpr ⟨ha_T, hMa_sq⟩
    refine Set.mem_iUnion₂.mpr ⟨a, ha_S, ?_⟩
    rw [hv_eq]
    exact Set.vadd_mem_vadd_set (Set.mem_univ_pi.mpr hw_ico)
  have hcube_vol : ∀ a : ι → ℤ, volume (cube a) = 1 := fun a => by
    dsimp [cube]
    rw [measure_vadd, Real.volume_pi_Ico]
    simp
  have hcube_real : ∀ a : ι → ℤ, volume.real (cube a) = 1 := fun a => by
    rw [Measure.real, hcube_vol a, ENNReal.toReal_one]
  have hunion_ne_top : volume (⋃ a ∈ S₀, cube a) ≠ ⊤ := by
    refine (MeasureTheory.measure_biUnion_lt_top S₀.finite_toSet fun a _ => ?_).ne
    rw [hcube_vol a]
    exact ENNReal.one_lt_top
  have hvol_le_card : volume.real E_in ≤ (S₀.card : ℝ) := by
    calc volume.real E_in
        ≤ volume.real (⋃ a ∈ S₀, cube a) := measureReal_mono hcover hunion_ne_top
      _ ≤ ∑ a ∈ S₀, volume.real (cube a) := measureReal_biUnion_finset_le S₀ cube
      _ = (S₀.card : ℝ) := by
          simp only [hcube_real, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hvol_eq : volume.real E_in =
      |(discr K : ℝ)| ^ (-((k : ℤ))) *
        (r_in ^ (2 * n) * (π ^ n / (n.factorial : ℝ))) := by
    have hve := volume_ellipsoid_explicit (blockMat_det_ne_zero K k) hι_card hr_in_nn
    dsimp [E_in, M]
    rw [hve, blockMat_det K k, _root_.zpow_neg, zpow_natCast]
  have hL_lt_vol : L * (t ^ (2 * eK)) ^ k < volume.real E_in := by
    have hvol_low := explicit_sphere_vol_lower K hε hε1 hL ht_pos
    have h_rin_eq : r_in = t * Real.exp (sphereTerm K + ε / 2) * √(2 * (n : ℝ)) := by
      dsimp [r_in]; rw [hdim_eq]
    rw [h_rin_eq] at hvol_eq
    exact hvol_low.trans_eq hvol_eq.symm
  let S : Finset (Fin (2 * k) → 𝓞 K) := S₀.map (packVec K (2 * k))
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_map]
    exact hL_lt_vol.trans_le hvol_le_card
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    have ha_sq : ∑ p, ((M *ᵥ fun j => (a j : ℝ)) p) ^ 2 ≤ r ^ 2 :=
      (Finset.mem_filter.mp ha).2
    rw [ms_packVec]
    have hdim_eq' : ((2 * k : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) = dim := rfl
    rw [show (↑(2 * k) : ℝ) * (Module.finrank ℚ K : ℝ) = dim from hdim_eq', div_le_iff₀ hdim_pos]
    calc ∑ p, ((M *ᵥ fun j => (a j : ℝ)) p) ^ 2
        ≤ r ^ 2 := ha_sq
      _ = (t * Real.exp (sphereTerm K + ε)) ^ 2 * dim := by
          dsimp [r]; rw [mul_pow, Real.sq_sqrt hdim_pos.le]

private def expSphereL (ε : ℝ) : ℝ := max 3 (3 / (2 * ε))

private lemma explicit_abundance {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    2 < expSphereL ε₀ ∧ 1 + 3 * (expSphereL ε₀)⁻¹ ≤ Real.exp ε₀ ^ 2 := by
  have hL_gt : 2 < expSphereL ε₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL_ge : 3 / (2 * ε₀) ≤ expSphereL ε₀ := le_max_right _ _
  have hL_pos : 0 < expSphereL ε₀ := by linarith
  have h1 : 3 * (expSphereL ε₀)⁻¹ ≤ 2 * ε₀ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * ε₀)).mp hL_ge
    linarith
  have hexp : 1 + 2 * ε₀ ≤ Real.exp ε₀ ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : 2 * ε₀ + 1 ≤ Real.exp (((2 : ℕ) : ℝ) * ε₀) := by
      simpa [Nat.cast_ofNat] using Real.add_one_le_exp (2 * ε₀)
    linarith
  exact ⟨hL_gt, by linarith⟩

private def sphK (K : Type) [Field K] [NumberField K] (ε L : ℝ) : ℕ :=
  Nat.ceil (40 * (L + 1) / ((ε / 2) ^ 2 * (Module.finrank ℚ K : ℝ))) + 1

private def sphC (K : Type) [Field K] [NumberField K] (ε L : ℝ) : ℝ :=
  Real.exp (sphereTerm K + ε / 2) * √(((2 * sphK K ε L : ℕ) : ℝ) * Module.finrank ℚ K)

private def sphTs (K : Type) [Field K] [NumberField K] (B ε L : ℝ) : ℝ :=
  let T_blk := 4 * rMatNorm K / (Real.exp (sphereTerm K) * (ε / 2)) + 1
  let A := Real.exp (sphereTerm K + ε / 2)
  let W := Real.exp (sphereTerm K + ε)
  let C := sphC K ε L
  max (max T_blk 1) ((1 + B ^ 2 + 2 * C * B) / (W ^ 2 - A ^ 2))

private lemma sphK_pos (K : Type) [Field K] [NumberField K] (ε L : ℝ) : 0 < sphK K ε L :=
  Nat.succ_pos _

private lemma sphC_pos (K : Type) [Field K] [NumberField K] (ε L : ℝ) : 0 < sphC K ε L := by
  have heK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hk : (0 : ℝ) < (2 * sphK K ε L : ℕ) := by exact_mod_cast Nat.mul_pos two_pos (sphK_pos K ε L)
  dsimp [sphC]; positivity

theorem explicit_sphere_samples (K : Type) [Field K] [NumberField K]
    {B L ε : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∀ t : ℝ, sphTs K B ε L ≤ t →
      ∀ m : ℕ, 0 < m →
        Nonempty (Shear.Samples K (m * (2 * sphK K ε L)) B L (Real.exp (sphereTerm K + ε)) (sphC K ε L) t) := by
  have he2 : 0 < ε / 2 := half_pos hε
  have he2_1 : ε / 2 ≤ 1 := by linarith
  have hblk := explicit_sphere_block K he2 he2_1 (zero_le_one.trans hL)
  let A := Real.exp (sphereTerm K + ε / 2)
  let W := Real.exp (sphereTerm K + ε)
  let C := sphC K ε L
  have heK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ha : 0 < A := Real.exp_pos _
  have hx : A < W := Real.exp_lt_exp.mpr (by linarith)
  have hp : 0 < W ^ 2 - A ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hx ha.le two_ne_zero)
  intro t ht m hm
  have ht_blk : 4 * rMatNorm K / (Real.exp (sphereTerm K) * (ε / 2)) + 1 ≤ t :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht_one : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_margin : (1 + B ^ 2 + 2 * C * B) / (W ^ 2 - A ^ 2) ≤ t := (le_max_right _ _).trans ht
  obtain ⟨S, hS, hms⟩ := hblk.2 t ht_blk
  have ht₀ : 0 ≤ t := zero_le_one.trans ht_one
  have hv : (t * A) ^ 2 + (1 + B ^ 2 + 2 * (C * t) * B) ≤ (t * W) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp ht_margin) ht₀,
      le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht_one]
  have h_sqrt_eq : √(((2 * (Nat.ceil (40 * (L + 1) / ((ε / 2) ^ 2 * (Module.finrank ℚ K : ℝ))) + 1) : ℕ) : ℝ) *
        (Module.finrank ℚ K : ℝ)) =
      √(((2 * sphK K ε L : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ)) := rfl
  have hsmall : ∀ (x : ↥S) (i : Fin (2 * sphK K ε L)) (σ : K →+* ℂ),
      ‖σ (x.val i)‖ ≤ C * t := fun x i σ => by
    have hb := Shear.bounded (mul_nonneg ht₀ ha.le) (hms _ x.property) i σ
    rw [h_sqrt_eq] at hb
    refine hb.trans_eq ?_
    dsimp [C, A, sphC]
    ring
  let _ : NeZero (2 * sphK K ε L) := ⟨Nat.ne_of_gt (Nat.mul_pos two_pos (sphK_pos K ε L))⟩
  let P : Shear.Samples K (2 * sphK K ε L) B L W C t :=
    { X := ↥S
      f := Function.Embedding.subtype _
      size := by
        change L * (t ^ (2 * Module.finrank ℚ K)) ^ (sphK K ε L) < _ at hS
        rw [Fintype.card_coe, ← pow_mul, ← mul_assoc, mul_comm (Module.finrank ℚ K) 2, pow_mul]
        exact hS.le
      small := hsmall
      power := fun x => (Shear.margin hB (hsmall x)).trans
        ((add_le_add_left (hms _ x.property) _).trans hv) }
  exact P.repeat hL ht₀ hm

private def basisBoundVal (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ ((RingOfIntegers.basis K i : 𝓞 K) : K)‖

private lemma basisBoundVal_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ basisBoundVal K :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma basisBoundVal_spec (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) :
    ∑ i, ‖σ ((RingOfIntegers.basis K i : 𝓞 K) : K)‖ ≤ basisBoundVal K :=
  Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ ((RingOfIntegers.basis K i : 𝓞 K) : K)‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)

private def boxK (K : Type) [Field K] [NumberField K] (ε : ℝ) : ℕ :=
  2 * sphK K (ε / 3) (expSphereL (ε / 3))

private def boxC (K : Type) [Field K] [NumberField K] (ε : ℝ) : ℝ :=
  basisBoundVal K + 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3)

private def boxW (K : Type) [Field K] [NumberField K] (ε : ℝ) : ℝ :=
  let B := basisBoundVal K
  let he := ε / 3
  let L := expSphereL he
  let C := sphC K he L
  let R := Real.exp (sphereTerm K + he)
  let Ts := sphTs K B he L
  Real.log (max 1 (2 * C * Real.exp he + (1 + B) / R + Ts)) + 1

private lemma explicit_shear_box (K : Type) [Field K] [NumberField K] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < boxK K ε ∧ 0 < boxC K ε ∧
    ∀ (n d p : ℕ) (hd : d ≤ n),
      Nat.Prime p → boxK K ε < n → boxW K ε ≤ Shear.unitWidth n d p →
      2 * (Module.finrank ℚ K : ℝ) * Shear.unitWidth n d p ≤ Real.log p →
      (boxK K ε : ℝ) * Real.log p ≤ ε / 3 * ((n : ℝ) - boxK K ε) →
      Nonempty (Shear.Box K n d p hd (boxC K ε) ε) := by
  have he : 0 < ε / 3 := by positivity
  have he2 : ε / 3 ≤ 2 := by linarith
  have hB : 0 ≤ basisBoundVal K := basisBoundVal_nonneg K
  have hB' : ∀ σ : K →+* ℂ, ∑ i, ‖σ ((RingOfIntegers.basis K i : 𝓞 K) : K)‖ ≤ basisBoundVal K :=
    basisBoundVal_spec K
  obtain ⟨hL_gt, hL'⟩ := explicit_abundance he
  have hL : 1 ≤ expSphereL (ε / 3) := by linarith
  have hk_pos : 0 < boxK K ε := Nat.mul_pos two_pos (sphK_pos K (ε / 3) (expSphereL (ε / 3)))
  have hC_sph : 0 < sphC K (ε / 3) (expSphereL (ε / 3)) :=
    sphC_pos K (ε / 3) (expSphereL (ε / 3))
  have hC_box : 0 < boxC K ε := by dsimp [boxC]; positivity
  refine ⟨hk_pos, hC_box, ?_⟩
  intro n d p hd hp hkn hw hρ hδ
  let k := boxK K ε
  let B := basisBoundVal K
  let he_r := ε / 3
  let L := expSphereL he_r
  let C := sphC K he_r L
  let R := Real.exp (sphereTerm K + he_r)
  let Ts := sphTs K B he_r L
  have hr : 0 < R := Real.exp_pos _
  let M : ℝ := max 1 (2 * C * Real.exp he_r + (1 + B) / R + Ts)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_sum : 2 * C * Real.exp he_r + (1 + B) / R + Ts ≤ M := le_max_right _ _
  have hTs_ge1 : 1 ≤ Ts := (le_max_right _ _).trans (le_max_left _ _)
  have h_all : ∀ u : ℝ, boxW K ε ≤ u →
      Real.log (2 * C) + he_r < u ∧ (1 + B) / R ≤ Real.exp u ∧ Ts ≤ Real.exp u := by
    intro u hu
    have hlogM_pos : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hu_gt_log : Real.log M < u := by
      have : boxW K ε = Real.log M + 1 := rfl
      linarith
    have hexp_gt : M < Real.exp u := by
      rw [← Real.exp_log (by positivity : 0 < M)]
      exact Real.exp_lt_exp.mpr hu_gt_log
    have hC1 : 2 * C * Real.exp he_r < M := by
      have h1 : 0 < (1 + B) / R := by positivity
      linarith
    have hC_log : Real.log (2 * C) + he_r < u := by
      have hlog1 : Real.log (2 * C * Real.exp he_r) < Real.log M :=
        Real.log_lt_log (by positivity) hC1
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog1
      exact hlog1.trans hu_gt_log
    have hBR : (1 + B) / R ≤ Real.exp u := by
      have h1 : 0 < 2 * C * Real.exp he_r := by positivity
      linarith
    have hTs_u : Ts ≤ Real.exp u := by
      have h1 : 0 < 2 * C * Real.exp he_r := by positivity
      have h2 : 0 < (1 + B) / R := by positivity
      linarith
    exact ⟨hC_log, hBR, hTs_u⟩
  obtain ⟨hm, hb, hb', hu, hu', hr'⟩ := Shear.adjust hk_pos hkn hd hp.pos he hδ
  obtain ⟨hc, _, _⟩ := h_all _ hw
  obtain ⟨_, ha, hts⟩ := h_all _ (hw.trans hu)
  have h₀ : 1 + B ^ 2 ≤ (Real.exp (Shear.unitWidth (n / k * k) d p) * R) ^ 2 := by
    refine le_trans (b := (1 + B) ^ 2) (by nlinarith) ?_
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mp ha) _
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (ModO K p)
  obtain ⟨s⟩ := explicit_sphere_samples K hB hL he he2 _ hts _ hm
  obtain ⟨U, x, h₁, h₂, h₃⟩ := s.assemble hb hp hd hb' hB hC_sph.le (Real.exp_pos _) h₀ hL_gt
    (Shear.survives_bound hC_sph hc hu' hρ hp) hr'
  exact Shear.build_box hd hp hB hB' hC_sph.le hu' hL' U x h₁ h₂ h₃

end ExplicitSphere

/-! ## Part 3: Constructive `Pool.Kit` for `ε_kit = (G : ℝ) ^ (-2)` -/

section ExplicitKit

private theorem explicit_pool_kits (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < boxK K ε ∧ 0 < boxC K ε ∧
      ∀ (T : Finset (FinPlace K)) (v : FinPlace K) (J : Type) [Fintype J] (Z n d : ℕ),
        Closed T → v ∉ T → v.e = 1 → v.f = 1 →
        Pool.denom J Z * d ≤ n → boxK K ε < n → boxW K ε ≤ Shear.unitWidth n d v.resPrime.val →
        2 * (Module.finrank ℚ K : ℝ) * Shear.unitWidth n (Pool.denom J Z * d) v.resPrime.val ≤
          Real.log v.resPrime.val →
        (boxK K ε : ℝ) * Real.log v.resPrime.val ≤ ε / 3 * ((n : ℝ) - boxK K ε) →
        Nonempty (Pool.Kit T v J Z n d (boxC K ε) ε) := by
  obtain ⟨hk_pos, hC_pos, hbox⟩ := explicit_shear_box K hε hε1
  refine ⟨hk_pos, hC_pos, ?_⟩
  intro T v J _ Z n d hT hnot he hf hd hkn hw hρ hδ
  obtain ⟨c, hc, hs⟩ := Pool.build (mt (hT.dvd_iff v).mp hnot) he hf
  refine ⟨⟨c, hc, hs, hT, he, hf, hk_pos.trans hkn, hd, fun l => Classical.choice ?_⟩⟩
  have hh := Nat.mul_le_mul_right d (Pool.count_le l)
  exact hbox n (Pool.count l * d) _ (hh.trans hd) v.resPrime.property hkn
    (hw.trans (Pool.wd_le v.resPrime.property.pos (Nat.le_mul_of_pos_left d (Pool.count_pos l))))
    ((mul_le_mul_of_nonneg_left (Pool.wd_le v.resPrime.property.pos hh) (by positivity)).trans hρ)
    hδ

private lemma batch_ge_pow_eventually (c : ℕ) :
    ∀ᶠ G : ℕ in atTop, (G : ℝ) ^ c ≤ (batch G : ℝ) := by
  have hlog : ∀ᶠ G : ℕ in atTop, (c : ℝ) ≤ Real.log (G : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (c : ℝ))
  filter_upwards [hlog, eventually_ge_atTop 1] with G hG hG1
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hc_pos : 0 ≤ Real.log (G : ℝ) := Real.log_nonneg (by exact_mod_cast hG1)
  have h1 : (c : ℝ) * Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hG hc_pos
  have h2 : (G : ℝ) ^ c ≤ Real.exp ((Real.log (G : ℝ)) ^ 2) := by
    conv_lhs => rw [← Real.exp_log hG_pos, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr h1
  exact h2.trans (Nat.le_ceil _)

private lemma exp_ratio_gt_eventually (A : ℝ) :
    ∀ᶠ u : ℝ in atTop, A * (u + 1) < Real.exp u := by
  have h1 : ∀ᶠ u : ℝ in atTop, 6 * (|A| + 1) ≤ u := eventually_ge_atTop _
  have h2 : ∀ᶠ u : ℝ in atTop, 1 ≤ u := eventually_ge_atTop 1
  filter_upwards [h1, h2] with u hu1 hu2
  have hu_nn : 0 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hexp2 : u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu_nn 2
  have hu_add : u + 1 ≤ 2 * u := by linarith
  have hA : A * (u + 1) ≤ |A| * (2 * u) := by
    calc A * (u + 1) ≤ |A| * (u + 1) := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
      _ ≤ |A| * (2 * u) := mul_le_mul_of_nonneg_left hu_add (abs_nonneg A)
  have hlt : |A| * (2 * u) < u ^ 2 / 2 := by
    have hcoeff : 2 * |A| < 3 * (|A| + 1) := by linarith [abs_nonneg A]
    have hmid : (3 * (|A| + 1)) * u ≤ (u / 2) * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu_nn
    calc |A| * (2 * u) = (2 * |A|) * u := by ring
      _ < (3 * (|A| + 1)) * u := mul_lt_mul_of_pos_right hcoeff hu_pos
      _ ≤ (u / 2) * u := hmid
      _ = u ^ 2 / 2 := by ring
  exact (hA.trans_lt hlt).trans_le hexp2

private def boxKCoeff (K : Type) [Field K] [NumberField K] : ℝ :=
  40 * 11 * 36 / (Module.finrank ℚ K : ℝ) + 2

private lemma boxKCoeff_pos (K : Type) [Field K] [NumberField K] : 0 < boxKCoeff K := by
  have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  dsimp [boxKCoeff]; positivity

private lemma explicit_box_growth_bounds (K : Type) [Field K] [NumberField K] :
    ∃ N_box : ℕ, 3 ≤ N_box ∧ ∀ G : ℕ, N_box ≤ G →
      let ε : ℝ := (G : ℝ) ^ (-2 : ℤ)
      (boxK K ε : ℝ) ≤ 2 * boxKCoeff K * (G : ℝ) ^ 6 ∧
      boxC K ε ≤ (G : ℝ) ^ 6 ∧
      boxW K ε ≤ 7 * Real.log (G : ℝ) := by
  have heK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have heK_real : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast heK_pos
  let B : ℝ := basisBoundVal K
  have hB : 0 ≤ B := basisBoundVal_nonneg K
  let k_coeff : ℝ := boxKCoeff K
  let R_min : ℝ := Real.exp (sphereTerm K)
  have hR_min_pos : 0 < R_min := Real.exp_pos _
  let C_sph_coeff : ℝ := Real.exp (sphereTerm K + 1) * √(2 * k_coeff * (Module.finrank ℚ K : ℝ))
  let C_box_coeff : ℝ := B + 2 * C_sph_coeff * Real.exp 1
  let T_blk_coeff : ℝ := 24 * rMatNorm K / Real.exp (sphereTerm K) + 1
  let W_gap_min : ℝ := Real.exp (2 * sphereTerm K) / 3
  have hW_gap_pos : 0 < W_gap_min := by positivity
  let T_s_coeff : ℝ := max (max T_blk_coeff 1) ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min)
  let W_lin_coeff : ℝ := 2 * C_sph_coeff * Real.exp 1 + (1 + B) / R_min + T_s_coeff
  let N_box : ℕ := max 9 (max (Nat.ceil C_box_coeff + 1) (Nat.ceil W_lin_coeff + 1))
  refine ⟨N_box, by omega, fun G hGM => ?_⟩
  intro ε
  have hG9 : 9 ≤ G := (le_max_left _ _).trans hGM
  have hG1 : 1 ≤ G := by omega
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
  have hG_ge9 : (9 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG9
  have hlogG : 2 ≤ Real.log (G : ℝ) := by
    have hexp2 : Real.exp 2 ≤ (9 : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
        _ ≤ 3 * 3 := mul_le_mul h1 h1 h1_nn (by norm_num)
        _ = 9 := by norm_num
    have hlt : Real.exp 2 ≤ (G : ℝ) := hexp2.trans hG_ge9
    exact (Real.le_log_iff_exp_le hG_pos).mpr hlt
  have hε_eq : ε = ((G : ℝ) ^ 2)⁻¹ := by simp [ε, _root_.zpow_neg]
  have hG2_ge1 : 1 ≤ (G : ℝ) ^ 2 := one_le_pow₀ hG_ge1
  have h_k_bound : (boxK K ε : ℝ) ≤ 2 * k_coeff * (G : ℝ) ^ 6 := by
    have hhe_eq : ε / 3 / 2 = (6 * (G : ℝ) ^ 2)⁻¹ := by rw [hε_eq]; ring
    have hL_le : expSphereL (ε / 3) ≤ 5 * (G : ℝ) ^ 2 := by
      dsimp [expSphereL]
      refine max_le (by nlinarith) ?_
      have hdiv : 3 / (2 * (ε / 3)) = (9 / 2) * (G : ℝ) ^ 2 := by rw [hε_eq]; field_simp; norm_num
      linarith
    have hL1_le : expSphereL (ε / 3) + 1 ≤ 11 * (G : ℝ) ^ 2 := by linarith
    have hL_nn : 0 ≤ expSphereL (ε / 3) := by dsimp [expSphereL]; positivity
    have hdiv_le : 40 * (expSphereL (ε / 3) + 1) / ((ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ)) ≤
        (40 * 11 * 36 / (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 6 := by
      rw [hhe_eq]
      have h1 : 40 * (expSphereL (ε / 3) + 1) / (((6 * (G : ℝ) ^ 2)⁻¹) ^ 2 * (Module.finrank ℚ K : ℝ)) =
          (40 * 36 / (Module.finrank ℚ K : ℝ)) * (expSphereL (ε / 3) + 1) * (G : ℝ) ^ 4 := by
        field_simp [heK_real.ne', hG_pos.ne']
        ring
      rw [h1]
      have hG4_nn : (0 : ℝ) ≤ (G : ℝ) ^ 4 := by positivity
      calc (40 * 36 / (Module.finrank ℚ K : ℝ)) * (expSphereL (ε / 3) + 1) * (G : ℝ) ^ 4
          ≤ (40 * 36 / (Module.finrank ℚ K : ℝ)) * (11 * (G : ℝ) ^ 2) * (G : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1_le (by positivity)) hG4_nn
        _ = (40 * 11 * 36 / (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 6 := by ring
    have hceil_le : (sphK K (ε / 3) (expSphereL (ε / 3)) : ℝ) ≤ k_coeff * (G : ℝ) ^ 6 := by
      dsimp [sphK]
      have hden_pos : 0 < (ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ) := by
        rw [hhe_eq]; positivity
      have harg_nn : 0 ≤ 40 * (expSphereL (ε / 3) + 1) / ((ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ)) :=
        div_nonneg (by linarith) hden_pos.le
      have hceil : (Nat.ceil (40 * (expSphereL (ε / 3) + 1) /
          ((ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ))) : ℝ) <
          40 * (expSphereL (ε / 3) + 1) / ((ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ)) + 1 :=
        Nat.ceil_lt_add_one harg_nn
      have hG6 : 1 ≤ (G : ℝ) ^ 6 := one_le_pow₀ hG_ge1
      have hk1 : (Nat.ceil (40 * (expSphereL (ε / 3) + 1) /
          ((ε / 3 / 2) ^ 2 * (Module.finrank ℚ K : ℝ))) : ℝ) + 1 ≤
          (40 * 11 * 36 / (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 6 + 2 * (G : ℝ) ^ 6 := by linarith
      simpa [k_coeff, boxKCoeff, add_mul] using hk1.trans_eq (by ring)
    dsimp [boxK]
    push_cast
    linarith
  have hε1 : ε ≤ 1 := by
    rw [hε_eq]
    exact inv_le_one_of_one_le₀ hG2_ge1
  have h_sphC_bound : sphC K (ε / 3) (expSphereL (ε / 3)) ≤ C_sph_coeff * (G : ℝ) ^ 3 := by
    dsimp [sphC, C_sph_coeff]
    have h_exp : Real.exp (sphereTerm K + ε / 3 / 2) ≤ Real.exp (sphereTerm K + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_sqrt : √(((boxK K ε : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
        √(2 * k_coeff * (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 3 := by
      have h1 : ((boxK K ε : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) ≤
          (2 * k_coeff * (Module.finrank ℚ K : ℝ)) * ((G : ℝ) ^ 3) ^ 2 := by
        calc ((boxK K ε : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ)
            ≤ (2 * k_coeff * (G : ℝ) ^ 6) * (Module.finrank ℚ K : ℝ) :=
              mul_le_mul_of_nonneg_right h_k_bound heK_real.le
          _ = (2 * k_coeff * (Module.finrank ℚ K : ℝ)) * ((G : ℝ) ^ 3) ^ 2 := by ring
      calc √(((boxK K ε : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ))
          ≤ √((2 * k_coeff * (Module.finrank ℚ K : ℝ)) * ((G : ℝ) ^ 3) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = √(2 * k_coeff * (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 3 := by
            rw [Real.sqrt_mul (by have := boxKCoeff_pos K; positivity), Real.sqrt_sq (by positivity)]
    have h_eq : ((2 * sphK K (ε / 3) (expSphereL (ε / 3)) : ℕ) : ℝ) = (boxK K ε : ℝ) := by
      dsimp [boxK]
    rw [h_eq]
    calc Real.exp (sphereTerm K + ε / 3 / 2) * √((boxK K ε : ℝ) * (Module.finrank ℚ K : ℝ))
        ≤ Real.exp (sphereTerm K + 1) * (√(2 * k_coeff * (Module.finrank ℚ K : ℝ)) * (G : ℝ) ^ 3) :=
          mul_le_mul h_exp h_sqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (sphereTerm K + 1) * √(2 * k_coeff * (Module.finrank ℚ K : ℝ))) * (G : ℝ) ^ 3 := by
          ring
  have hC_bound : boxC K ε ≤ C_box_coeff * (G : ℝ) ^ 3 := by
    dsimp [boxC, C_box_coeff]
    have h1 : B ≤ B * (G : ℝ) ^ 3 := le_mul_of_one_le_right hB (one_le_pow₀ hG_ge1)
    have h_exp3 : Real.exp (ε / 3) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 : 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) ≤
        2 * (C_sph_coeff * (G : ℝ) ^ 3) * Real.exp 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_sphC_bound zero_le_two) h_exp3
        (Real.exp_pos _).le (by positivity)
    linarith
  have hC_le_G6 : boxC K ε ≤ (G : ℝ) ^ 6 := by
    have hCbox_le : C_box_coeff ≤ (G : ℝ) := by
      have hceil := (le_max_left _ _).trans ((le_max_right _ _).trans hGM)
      have hr : (Nat.ceil C_box_coeff : ℝ) + 1 ≤ (G : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil C_box_coeff]
    calc boxC K ε ≤ C_box_coeff * (G : ℝ) ^ 3 := hC_bound
      _ ≤ (G : ℝ) * (G : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hCbox_le (by positivity)
      _ = (G : ℝ) ^ 4 := by ring
      _ ≤ (G : ℝ) ^ 6 := pow_le_pow_right₀ hG_ge1 (by norm_num)
  have hTs_bound : sphTs K B (ε / 3) (expSphereL (ε / 3)) ≤ T_s_coeff * (G : ℝ) ^ 5 := by
    have hG5_ge1 : 1 ≤ (G : ℝ) ^ 5 := one_le_pow₀ hG_ge1
    have hT_blk : 4 * rMatNorm K / (Real.exp (sphereTerm K) * (ε / 3 / 2)) + 1 ≤
        T_blk_coeff * (G : ℝ) ^ 5 := by
      have h1 : 4 * rMatNorm K / (Real.exp (sphereTerm K) * (ε / 3 / 2)) + 1 =
          (24 * rMatNorm K / Real.exp (sphereTerm K)) * (G : ℝ) ^ 2 + 1 := by
        rw [hε_eq]
        field_simp [hR_min_pos.ne', hG_pos.ne']
        ring
      rw [h1]
      have hG2_le_G5 : (G : ℝ) ^ 2 ≤ (G : ℝ) ^ 5 := pow_le_pow_right₀ hG_ge1 (by norm_num)
      have h_mul : (24 * rMatNorm K / Real.exp (sphereTerm K)) * (G : ℝ) ^ 2 ≤
          (24 * rMatNorm K / Real.exp (sphereTerm K)) * (G : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_left hG2_le_G5 (by have := one_le_rMatNorm K; positivity)
      calc (24 * rMatNorm K / Real.exp (sphereTerm K)) * (G : ℝ) ^ 2 + 1
          ≤ (24 * rMatNorm K / Real.exp (sphereTerm K)) * (G : ℝ) ^ 5 + (G : ℝ) ^ 5 :=
            add_le_add h_mul hG5_ge1
        _ = T_blk_coeff * (G : ℝ) ^ 5 := by dsimp [T_blk_coeff]; ring
    have hW_gap : W_gap_min / (G : ℝ) ^ 2 ≤
        (Real.exp (sphereTerm K + ε / 3)) ^ 2 - (Real.exp (sphereTerm K + ε / 3 / 2)) ^ 2 := by
      have hε_nn : 0 ≤ ε := by rw [hε_eq]; positivity
      have hexp_diff : Real.exp (ε / 3) - 1 ≥ ε / 3 := by linarith [Real.add_one_le_exp (ε / 3)]
      have h1 : (Real.exp (sphereTerm K + ε / 3)) ^ 2 - (Real.exp (sphereTerm K + ε / 3 / 2)) ^ 2 =
          Real.exp (2 * sphereTerm K + ε / 3) * (Real.exp (ε / 3) - 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have he1 : Real.exp ((2 : ℕ) * (sphereTerm K + ε / 3)) =
            Real.exp (2 * sphereTerm K + ε / 3) * Real.exp (ε / 3) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have he2 : Real.exp ((2 : ℕ) * (sphereTerm K + ε / 3 / 2)) =
            Real.exp (2 * sphereTerm K + ε / 3) := by
          congr 1; push_cast; ring
        rw [he1, he2]; ring
      rw [h1]
      have h_ge1 : Real.exp (2 * sphereTerm K) ≤ Real.exp (2 * sphereTerm K + ε / 3) :=
        Real.exp_le_exp.mpr (by linarith)
      calc W_gap_min / (G : ℝ) ^ 2
          = Real.exp (2 * sphereTerm K) * (ε / 3) := by
            dsimp [W_gap_min]; rw [hε_eq]; ring
        _ ≤ Real.exp (2 * sphereTerm K + ε / 3) * (Real.exp (ε / 3) - 1) :=
            mul_le_mul h_ge1 hexp_diff (by positivity) (Real.exp_pos _).le
    have h_margin : (1 + B ^ 2 + 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * B) /
        ((Real.exp (sphereTerm K + ε / 3)) ^ 2 - (Real.exp (sphereTerm K + ε / 3 / 2)) ^ 2) ≤
        ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min) * (G : ℝ) ^ 5 := by
      have hG3_ge1 : 1 ≤ (G : ℝ) ^ 3 := one_le_pow₀ hG_ge1
      have hnum : 1 + B ^ 2 + 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * B ≤
          (1 + B ^ 2 + 2 * C_sph_coeff * B) * (G : ℝ) ^ 3 := by
        have hB1 : 1 ≤ 1 * (G : ℝ) ^ 3 := by linarith
        have hB2 : B ^ 2 ≤ B ^ 2 * (G : ℝ) ^ 3 := le_mul_of_one_le_right (sq_nonneg B) hG3_ge1
        have hB3 : 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * B ≤ 2 * (C_sph_coeff * (G : ℝ) ^ 3) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sphC_bound zero_le_two) hB
        linarith
      have hden_pos : 0 < W_gap_min / (G : ℝ) ^ 2 := by positivity
      calc (1 + B ^ 2 + 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * B) /
            ((Real.exp (sphereTerm K + ε / 3)) ^ 2 - (Real.exp (sphereTerm K + ε / 3 / 2)) ^ 2)
          ≤ ((1 + B ^ 2 + 2 * C_sph_coeff * B) * (G : ℝ) ^ 3) / (W_gap_min / (G : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hW_gap
        _ = ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min) * (G : ℝ) ^ 5 := by
            field_simp [hW_gap_pos.ne', hG_pos.ne']
    dsimp [sphTs, T_s_coeff]
    have hT_blk' : 4 * rMatNorm K / (Real.exp (sphereTerm K) * (ε / 3 / 2)) + 1 ≤
        max (max T_blk_coeff 1) ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min) * (G : ℝ) ^ 5 :=
      hT_blk.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    have h1' : (1 : ℝ) ≤
        max (max T_blk_coeff 1) ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min) * (G : ℝ) ^ 5 :=
      hG5_ge1.trans (le_mul_of_one_le_left (by positivity)
        ((le_max_right _ _).trans (le_max_left _ _)))
    have h_m' : (1 + B ^ 2 + 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * B) /
        ((Real.exp (sphereTerm K + ε / 3)) ^ 2 - (Real.exp (sphereTerm K + ε / 3 / 2)) ^ 2) ≤
        max (max T_blk_coeff 1) ((1 + B ^ 2 + 2 * C_sph_coeff * B) / W_gap_min) * (G : ℝ) ^ 5 :=
      h_margin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact max_le (max_le hT_blk' h1') h_m'
  have hW_bound : boxW K ε ≤ 7 * Real.log (G : ℝ) := by
    have h_inner : 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) +
        (1 + B) / Real.exp (sphereTerm K + ε / 3) + sphTs K B (ε / 3) (expSphereL (ε / 3)) ≤
        W_lin_coeff * (G : ℝ) ^ 5 := by
      have h1 : 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) ≤
          2 * C_sph_coeff * Real.exp 1 * (G : ℝ) ^ 5 := by
        have hG3_le_G5 : (G : ℝ) ^ 3 ≤ (G : ℝ) ^ 5 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        have h_exp3 : Real.exp (ε / 3) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        calc 2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3)
            ≤ 2 * (C_sph_coeff * (G : ℝ) ^ 3) * Real.exp 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_sphC_bound zero_le_two) h_exp3
                (Real.exp_pos _).le (by positivity)
          _ = (2 * C_sph_coeff * Real.exp 1) * (G : ℝ) ^ 3 := by ring
          _ ≤ (2 * C_sph_coeff * Real.exp 1) * (G : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left hG3_le_G5 (by positivity)
      have h2 : (1 + B) / Real.exp (sphereTerm K + ε / 3) ≤ ((1 + B) / R_min) * (G : ℝ) ^ 5 := by
        have hG5 : 1 ≤ (G : ℝ) ^ 5 := one_le_pow₀ hG_ge1
        have hR : R_min ≤ Real.exp (sphereTerm K + ε / 3) := by
          have hε_nn : 0 ≤ ε := by rw [hε_eq]; positivity
          exact Real.exp_le_exp.mpr (by linarith)
        calc (1 + B) / Real.exp (sphereTerm K + ε / 3)
            ≤ (1 + B) / R_min := div_le_div_of_nonneg_left (by positivity) hR_min_pos hR
          _ ≤ ((1 + B) / R_min) * (G : ℝ) ^ 5 := le_mul_of_one_le_right (by positivity) hG5
      dsimp [W_lin_coeff]
      linarith [h1, h2, hTs_bound]
    have hW_lin_le : W_lin_coeff ≤ (G : ℝ) := by
      have hceil := (le_max_right _ _).trans ((le_max_right _ _).trans hGM)
      have hr : (Nat.ceil W_lin_coeff : ℝ) + 1 ≤ (G : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil W_lin_coeff]
    have hmax_le : max 1 (2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) +
        (1 + B) / Real.exp (sphereTerm K + ε / 3) + sphTs K B (ε / 3) (expSphereL (ε / 3))) ≤
        (G : ℝ) ^ 6 := by
      refine max_le (one_le_pow₀ hG_ge1) ?_
      calc _ ≤ W_lin_coeff * (G : ℝ) ^ 5 := h_inner
        _ ≤ (G : ℝ) * (G : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hW_lin_le (by positivity)
        _ = (G : ℝ) ^ 6 := by ring
    have hlog_le : Real.log (max 1 (2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) +
        (1 + B) / Real.exp (sphereTerm K + ε / 3) + sphTs K B (ε / 3) (expSphereL (ε / 3)))) ≤
        6 * Real.log (G : ℝ) := by
      have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      simpa [Real.log_pow] using h
    have h1_le_log : 1 ≤ Real.log (G : ℝ) := by linarith
    dsimp [boxW]
    change Real.log (max 1 (2 * sphC K (ε / 3) (expSphereL (ε / 3)) * Real.exp (ε / 3) +
      (1 + B) / Real.exp (sphereTerm K + ε / 3) + sphTs K B (ε / 3) (expSphereL (ε / 3)))) + 1 ≤
      7 * Real.log (G : ℝ)
    linarith
  exact ⟨h_k_bound, hC_le_G6, hW_bound⟩

theorem explicit_pool_kit_eventually (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (T_kit : Finset (FinPlace K)) (hcl : Closed T_kit)
    (J₀ : Type) [Fintype J₀] [Nonempty J₀] (Z₀ : ℕ) :
    ∃ C_v : ℝ, 0 < C_v ∧ ∀ᶠ G : ℕ in atTop,
      ∃ (v_kit : FinPlace K) (d_kit : ℕ) (C_kit : ℝ),
        v_kit ∉ T_kit ∧ v_kit.e = 1 ∧ v_kit.f = 1 ∧
        2 < Real.log (v_kit.resPrime.val : ℝ) ∧
        Real.log (v_kit.resPrime.val : ℝ) ≤ C_v * Real.log (G : ℝ) ∧
        0 < d_kit ∧ Pool.denom J₀ Z₀ * d_kit ≤ batch G ∧
        0 < C_kit ∧ C_kit ≤ (G : ℝ) ^ 6 ∧
        Nonempty (Pool.Kit T_kit v_kit J₀ Z₀ (batch G) d_kit C_kit ((G : ℝ) ^ (-2 : ℤ))) := by
  have heK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have heK_real : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast heK_pos
  have hden_pos_nat : 0 < Pool.denom J₀ Z₀ := denom_pos (J₀ := J₀) Z₀
  have hden_pos : (0 : ℝ) < (Pool.denom J₀ Z₀ : ℝ) := by exact_mod_cast hden_pos_nat
  let C_u : ℝ := 28 * (Module.finrank ℚ K : ℝ) * (Pool.denom J₀ Z₀ : ℝ) + 1
  have hCu_pos : 0 < C_u := by positivity
  refine ⟨C_u + 1, by positivity, ?_⟩
  obtain ⟨c_el, C_el, hc_el, _, h_el⟩ := PrimeSplit.many_eligible K
  obtain ⟨N_box, hN_box3, h_box_growth⟩ := explicit_box_growth_bounds K
  let k_coeff : ℝ := boxKCoeff K
  let α_hi : ℝ := 1 / (2 * (Module.finrank ℚ K : ℝ) * (Pool.denom J₀ Z₀ : ℝ))
  have hα_hi_pos : 0 < α_hi := by positivity
  have hu_tend : Tendsto (fun G : ℕ => C_u * Real.log (G : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hCu_pos
  have h_el_G : ∀ᶠ G : ℕ in atTop, ∃ S : Finset Nat.Primes,
      c_el * Real.exp (C_u * Real.log (G : ℝ)) ≤ S.card * (C_u * Real.log (G : ℝ) + 1) ∧
      ∀ p ∈ S, Real.exp (C_u * Real.log (G : ℝ)) < (p.val : ℝ) ∧
        (p.val : ℝ) ≤ Real.exp (C_u * Real.log (G : ℝ)) * 2 ∧ Eligible K C_el p :=
    hu_tend.eventually h_el
  have h_card_G : ∀ᶠ G : ℕ in atTop,
      ((T_kit.card : ℝ) / c_el) * (C_u * Real.log (G : ℝ) + 1) <
        Real.exp (C_u * Real.log (G : ℝ)) :=
    hu_tend.eventually (exp_ratio_gt_eventually ((T_kit.card : ℝ) / c_el))
  have h_log_ge : ∀ᶠ G : ℕ in atTop, 2 ≤ Real.log (G : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  let M_const : ℕ := max N_box
    (Nat.ceil (2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) + 4 / α_hi + 2))
  filter_upwards [eventually_ge_atTop M_const, h_el_G, h_card_G, h_log_ge,
    batch_ge_pow_eventually 10] with G hGM hS hcard hlogG hbatch
  have hGN : N_box ≤ G := (le_max_left _ _).trans hGM
  have hG3 : 3 ≤ G := le_trans hN_box3 hGN
  have hG1 : 1 ≤ G := by omega
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
  let ε : ℝ := (G : ℝ) ^ (-2 : ℤ)
  have hε_eq : ε = ((G : ℝ) ^ 2)⁻¹ := by simp [ε, _root_.zpow_neg]
  have hε_pos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hG_ge1)
  obtain ⟨h_k_bound, hC_le_G6, hW_bound⟩ := h_box_growth G hGN
  obtain ⟨S, hS_card, hS_mem⟩ := hS
  let taken := T_kit.image FinPlace.resPrime
  have htaken_lt : taken.card < S.card := by
    have htaken_le : (taken.card : ℝ) ≤ (T_kit.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hS_pos : (0 : ℝ) < C_u * Real.log (G : ℝ) + 1 := by positivity
    have h_mul : (taken.card : ℝ) * (C_u * Real.log (G : ℝ) + 1) <
        c_el * Real.exp (C_u * Real.log (G : ℝ)) := by
      have h1 : ((T_kit.card : ℝ) / c_el) * (C_u * Real.log (G : ℝ) + 1) <
          Real.exp (C_u * Real.log (G : ℝ)) := hcard
      have h2 := mul_lt_mul_of_pos_left h1 hc_el
      have h3 : c_el * ((T_kit.card : ℝ) / c_el * (C_u * Real.log (G : ℝ) + 1)) =
          (T_kit.card : ℝ) * (C_u * Real.log (G : ℝ) + 1) := by
        field_simp [hc_el.ne']
      rw [h3] at h2
      exact (mul_le_mul_of_nonneg_right htaken_le hS_pos.le).trans_lt h2
    have h_fin : (taken.card : ℝ) * (C_u * Real.log (G : ℝ) + 1) <
        (S.card : ℝ) * (C_u * Real.log (G : ℝ) + 1) := h_mul.trans_le hS_card
    exact_mod_cast lt_of_mul_lt_mul_right h_fin hS_pos.le
  have hdiff_ne : (S \ taken).Nonempty := Finset.card_pos.mp (by
    have hcard_le := Finset.card_le_card_sdiff_add_card (s := S) (t := taken)
    omega)
  obtain ⟨p, hp_mem⟩ := hdiff_ne
  obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp_mem
  obtain ⟨hp_lo, hp_hi, hp_el⟩ := hS_mem p hpS
  obtain ⟨v_kit, _b, rfl, _habv, he, hf, _hspan, _harch⟩ := hp_el
  have hv_not : v_kit ∉ T_kit := fun hmem =>
    hp_not (Finset.mem_image.mpr ⟨v_kit, hmem, rfl⟩)
  have hp_pos : (0 : ℝ) < (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
  have hlog_lo : C_u * Real.log (G : ℝ) < Real.log (v_kit.resPrime.val : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hp_pos]
    exact hp_lo
  have hlog_gt2 : 2 < Real.log (v_kit.resPrime.val : ℝ) := by
    have hCu_ge1 : 1 ≤ C_u := by dsimp [C_u]; linarith [show (0 : ℝ) ≤ 28 * (Module.finrank ℚ K : ℝ) * (Pool.denom J₀ Z₀ : ℝ) by positivity]
    nlinarith
  have hlog_pos : 0 < Real.log (v_kit.resPrime.val : ℝ) := lt_trans zero_lt_two hlog_gt2
  have hlog_hi : Real.log (v_kit.resPrime.val : ℝ) ≤ (C_u + 1) * Real.log (G : ℝ) := by
    have h1 := Real.log_le_log hp_pos hp_hi
    rw [Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    have hlog2_le : Real.log 2 ≤ Real.log (G : ℝ) := by
      have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (show 2 ≤ G by omega)
      exact Real.log_le_log zero_lt_two this
    linarith
  have hW_ratio : boxW K ε / Real.log (v_kit.resPrime.val : ℝ) ≤ α_hi / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have h_mul : boxW K ε ≤ 7 * Real.log (G : ℝ) := hW_bound
    have h2 : 7 * Real.log (G : ℝ) ≤ (α_hi / 2) * (C_u * Real.log (G : ℝ)) := by
      have hCu_ge : 28 * (Module.finrank ℚ K : ℝ) * (Pool.denom J₀ Z₀ : ℝ) ≤ C_u := by
        dsimp [C_u]; linarith
      have h7 : 7 ≤ (α_hi / 2) * C_u := by
        have h_eq : (7 : ℝ) = (α_hi / 2) * (28 * (Module.finrank ℚ K : ℝ) * (Pool.denom J₀ Z₀ : ℝ)) := by
          dsimp [α_hi]; field_simp [heK_real.ne', hden_pos.ne']; ring
        exact h_eq.le.trans (mul_le_mul_of_nonneg_left hCu_ge (by positivity))
      calc 7 * Real.log (G : ℝ)
          ≤ ((α_hi / 2) * C_u) * Real.log (G : ℝ) :=
            mul_le_mul_of_nonneg_right h7 (by linarith)
        _ = (α_hi / 2) * (C_u * Real.log (G : ℝ)) := mul_assoc _ _ _
    have h3 : (α_hi / 2) * (C_u * Real.log (G : ℝ)) ≤ (α_hi / 2) * Real.log (v_kit.resPrime.val : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lo.le (by positivity)
    exact h_mul.trans (h2.trans h3)
  let α_lo : ℝ := max 0 (boxW K ε / Real.log (v_kit.resPrime.val : ℝ))
  have hα_lo_le : α_lo ≤ α_hi / 2 := max_le (by positivity) hW_ratio
  let n_kit : ℕ := batch G
  let d_kit : ℕ := max 1 (Nat.ceil (α_lo * (n_kit : ℝ)))
  have hd_pos : 0 < d_kit := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_gap_cond : (1 : ℝ) ≤ (α_hi / 2) * (n_kit : ℝ) := by
    have hM_last : 4 / α_hi + 1 ≤ (G : ℝ) := by
      have hceil := (le_max_right _ _).trans hGM
      have hsum_le : Nat.ceil (2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) + 4 / α_hi + 2) ≤ G := hceil
      have h1 : 4 / α_hi + 2 ≤ (G : ℝ) := by
        have h2 : 2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) + 4 / α_hi + 2 ≤ (G : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hsum_le)
        have hk_nn : 0 ≤ k_coeff := (boxKCoeff_pos K).le
        have h3 : 0 ≤ 2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) := by positivity
        linarith
      linarith
    have hG_le_n : (G : ℝ) ≤ (n_kit : ℝ) := by
      have hG10 : (G : ℝ) ^ 10 ≤ (n_kit : ℝ) := hbatch
      have hG_le10 : (G : ℝ) ≤ (G : ℝ) ^ 10 := by
        calc (G : ℝ) = (G : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (G : ℝ) ^ 10 := pow_le_pow_right₀ hG_ge1 (by norm_num)
      exact hG_le10.trans hG10
    have h4 : 4 / α_hi ≤ (n_kit : ℝ) := by linarith
    have h5 : 4 ≤ α_hi * (n_kit : ℝ) := (div_le_iff₀' hα_hi_pos).mp h4
    linarith
  have hd_hi : (d_kit : ℝ) ≤ α_hi * (n_kit : ℝ) := by
    have hceil : (Nat.ceil (α_lo * (n_kit : ℝ)) : ℝ) < α_lo * (n_kit : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    have h1 : (1 : ℝ) ≤ α_hi * (n_kit : ℝ) := by linarith
    have h2 : α_lo * (n_kit : ℝ) + 1 ≤ α_hi * (n_kit : ℝ) := by
      have : α_lo * (n_kit : ℝ) ≤ (α_hi / 2) * (n_kit : ℝ) :=
        mul_le_mul_of_nonneg_right hα_lo_le (Nat.cast_nonneg _)
      linarith
    have hmax : (d_kit : ℝ) = max (1 : ℝ) (Nat.ceil (α_lo * (n_kit : ℝ)) : ℝ) := by
      simp [d_kit, Nat.cast_max]
    rw [hmax]
    exact max_le h1 (hceil.le.trans h2)
  have hden_d : Pool.denom J₀ Z₀ * d_kit ≤ n_kit := by
    have hreal : (Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) ≤ (n_kit : ℝ) := by
      calc (Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ)
          ≤ (Pool.denom J₀ Z₀ : ℝ) * (α_hi * (n_kit : ℝ)) :=
            mul_le_mul_of_nonneg_left hd_hi hden_pos.le
        _ = (n_kit : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) := by
            dsimp [α_hi]; field_simp [hden_pos.ne']
        _ ≤ (n_kit : ℝ) := div_le_self (Nat.cast_nonneg _) (by
            have : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast heK_pos
            linarith)
    exact_mod_cast hreal
  obtain ⟨hk_pos, hC_pos, hkits⟩ := explicit_pool_kits K hε_pos hε1
  have hM_coeff_le : 2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) ≤ (G : ℝ) := by
    have hceil := (le_max_right _ _).trans hGM
    have h2 : 2 * (2 * k_coeff) + 6 * k_coeff * (C_u + 1) + 4 / α_hi + 2 ≤ (G : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h3 : 0 ≤ 4 / α_hi := by positivity
    linarith
  have hk_lt : boxK K ε < n_kit := by
    have hk_pos_c : 0 < k_coeff := boxKCoeff_pos K
    have hG7_lt : (boxK K ε : ℝ) < (n_kit : ℝ) := by
      calc (boxK K ε : ℝ) ≤ (2 * k_coeff) * (G : ℝ) ^ 6 := h_k_bound
        _ < (2 * (2 * k_coeff)) * (G : ℝ) ^ 6 := by nlinarith [pow_pos hG_pos 6]
        _ ≤ (G : ℝ) * (G : ℝ) ^ 6 := by
            have hle : 2 * (2 * k_coeff) ≤ (G : ℝ) := by
              have : 0 ≤ 6 * k_coeff * (C_u + 1) := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (G : ℝ) ^ 7 := by ring
        _ ≤ (G : ℝ) ^ 10 := pow_le_pow_right₀ hG_ge1 (by norm_num)
        _ ≤ (n_kit : ℝ) := hbatch
    exact_mod_cast hG7_lt
  have hW_le : boxW K ε ≤ Shear.unitWidth n_kit d_kit v_kit.resPrime.val := by
    have hn_pos : (0 : ℝ) < (n_kit : ℝ) := by exact_mod_cast lt_of_lt_of_le hk_pos hk_lt.le
    have hceil_le : α_lo * (n_kit : ℝ) ≤ (d_kit : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (α_lo * (n_kit : ℝ))))
    have hratio : boxW K ε / Real.log (v_kit.resPrime.val : ℝ) ≤ (d_kit : ℝ) / (n_kit : ℝ) :=
      le_trans (le_max_right (0 : ℝ) _) ((le_div_iff₀ hn_pos).mpr hceil_le)
    rw [Shear.unitWidth, ← div_le_iff₀ hlog_pos]
    exact hratio
  have hρ_le : 2 * (Module.finrank ℚ K : ℝ) *
      Shear.unitWidth n_kit (Pool.denom J₀ Z₀ * d_kit) v_kit.resPrime.val ≤
      Real.log v_kit.resPrime.val := by
    have hn_pos : (0 : ℝ) < (n_kit : ℝ) := by exact_mod_cast lt_of_lt_of_le hk_pos hk_lt.le
    rw [Shear.unitWidth, Nat.cast_mul]
    have h1 : 2 * (Module.finrank ℚ K : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hn_pos]
      calc 2 * (Module.finrank ℚ K : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ))
          ≤ 2 * (Module.finrank ℚ K : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (α_hi * (n_kit : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_hi hden_pos.le) (by positivity)
        _ = (n_kit : ℝ) := by dsimp [α_hi]; field_simp [hden_pos.ne', heK_real.ne']
    calc 2 * (Module.finrank ℚ K : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ) *
          Real.log (v_kit.resPrime.val : ℝ))
        = (2 * (Module.finrank ℚ K : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ))) *
            Real.log (v_kit.resPrime.val : ℝ) := by ring
      _ ≤ 1 * Real.log (v_kit.resPrime.val : ℝ) := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ = Real.log (v_kit.resPrime.val : ℝ) := one_mul _
  have hδ_le : (boxK K ε : ℝ) * Real.log v_kit.resPrime.val ≤
      ε / 3 * ((n_kit : ℝ) - boxK K ε) := by
    have hk_nn : 0 ≤ k_coeff := (boxKCoeff_pos K).le
    have h_mul : (boxK K ε : ℝ) + (3 / ε) * ((boxK K ε : ℝ) * Real.log v_kit.resPrime.val) ≤
        (n_kit : ℝ) := by
      have h3e : 3 / ε = 3 * (G : ℝ) ^ 2 := by rw [hε_eq]; field_simp [hG_pos.ne']
      rw [h3e]
      have hlog_G : Real.log (v_kit.resPrime.val : ℝ) ≤ (C_u + 1) * (G : ℝ) := by
        have hlg : Real.log (G : ℝ) ≤ (G : ℝ) := (Real.log_le_sub_one_of_pos hG_pos).trans (by linarith)
        exact hlog_hi.trans (mul_le_mul_of_nonneg_left hlg (by positivity))
      have h_mul1 : (boxK K ε : ℝ) * Real.log (v_kit.resPrime.val : ℝ) ≤
          (2 * k_coeff * (G : ℝ) ^ 6) * ((C_u + 1) * (G : ℝ)) :=
        mul_le_mul h_k_bound hlog_G (Real.log_nonneg (by exact_mod_cast v_kit.resPrime.property.pos))
          (by positivity)
      calc (boxK K ε : ℝ) + 3 * (G : ℝ) ^ 2 * ((boxK K ε : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
          ≤ 2 * k_coeff * (G : ℝ) ^ 6 +
              3 * (G : ℝ) ^ 2 * ((2 * k_coeff * (G : ℝ) ^ 6) * ((C_u + 1) * (G : ℝ))) :=
            add_le_add h_k_bound (mul_le_mul_of_nonneg_left h_mul1 (by positivity))
        _ ≤ (2 * k_coeff + 6 * k_coeff * (C_u + 1)) * (G : ℝ) ^ 9 := by
            have hG6_le_9 : (G : ℝ) ^ 6 ≤ (G : ℝ) ^ 9 := pow_le_pow_right₀ hG_ge1 (by norm_num)
            have h_left : 2 * k_coeff * (G : ℝ) ^ 6 ≤ 2 * k_coeff * (G : ℝ) ^ 9 :=
              mul_le_mul_of_nonneg_left hG6_le_9 (by positivity)
            have h_right : 3 * (G : ℝ) ^ 2 * ((2 * k_coeff * (G : ℝ) ^ 6) * ((C_u + 1) * (G : ℝ))) =
                6 * k_coeff * (C_u + 1) * (G : ℝ) ^ 9 := by ring
            linarith
        _ ≤ (G : ℝ) * (G : ℝ) ^ 9 := by
            have hle : 2 * k_coeff + 6 * k_coeff * (C_u + 1) ≤ (G : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (G : ℝ) ^ 10 := by ring
        _ ≤ (n_kit : ℝ) := hbatch
    have hmul2 : (3 / ε) * ((boxK K ε : ℝ) * Real.log v_kit.resPrime.val) ≤ (n_kit : ℝ) - (boxK K ε : ℝ) := by
      linarith
    have h3 : (boxK K ε : ℝ) * Real.log v_kit.resPrime.val ≤
        (ε / 3) * ((n_kit : ℝ) - (boxK K ε : ℝ)) := by
      have hpos3e : 0 < ε / 3 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hmul2 hpos3e.le
      have hcancel : (ε / 3) * (3 / ε) = 1 := by field_simp [hε_pos.ne']
      rw [← mul_assoc, hcancel, one_mul] at h1
      exact h1
    exact h3
  exact ⟨v_kit, d_kit, boxC K ε, hv_not, he, hf, hlog_gt2, hlog_hi, hd_pos, hden_d,
    hC_pos, hC_le_G6, hkits T_kit v_kit J₀ Z₀ n_kit d_kit hcl hv_not he hf hden_d hk_lt hW_le hρ_le hδ_le⟩

end ExplicitKit

end

end Erdos137.FinalPlanBox

#print axioms Erdos137.FinalPlanBox.exp_nat_le_mul_pow_div_factorial
#print axioms Erdos137.FinalPlanBox.normalizedVol_lower
#print axioms Erdos137.FinalPlanBox.explicit_sphere_block
#print axioms Erdos137.FinalPlanBox.explicit_sphere_samples
#print axioms Erdos137.FinalPlanBox.explicit_pool_kit_eventually
