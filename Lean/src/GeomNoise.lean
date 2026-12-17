import GeomRealNode
import Mathlib.Analysis.InnerProductSpace.Basic

/- Exact finite-alphabet variant of S A.4 for signed blocks.
   Subtract the actual mean of each noise alphabet at the node.
   The symmetric part has zero diagonal, hence no pseudo-variance term
   is needed on the diagonal. -/
noncomputable section
namespace Erdos137.Relative.Joint.Noise
open Finset Matrix Hermite
open scoped Classical Matrix BigOperators ComplexConjugate RealInnerProductSpace NNRat

variable {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]

def swap (i : I) : (Ω × (I → Ω)) ≃ (Ω × (I → Ω)) :=
  Equiv.mk (fun z => (z.2 i, Function.update z.2 i z.1))
    (fun z => (z.2 i, Function.update z.2 i z.1))
    (by rintro ⟨a,f⟩; simp) (by rintro ⟨a,f⟩; simp)

theorem replace {R : Type} [AddCommMonoid R] [Module ℚ≥0 R] (i : I) (f : (I → Ω) → R) :
    (𝔼 x, f x) = 𝔼 x : I → Ω, 𝔼 a, f (Function.update x i a) := by
  have h := Fintype.expect_equiv (swap i)
    (fun z => f (Function.update z.2 i z.1)) (fun z => f z.2) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product,expect_comm] at h
  simpa using h.symm

def center (f : Ω → ℂ) (x : Ω) := f x - (𝔼 y, f y)

theorem centered (f : Ω → ℂ) : (𝔼 x, center f x) = 0 := by
  simp [center,expect_sub_distrib]

theorem variance (f : Ω → ℂ) (hf : ∀ x, ‖f x‖ = 1) : (𝔼 x, ‖center f x‖^2) ≤ 1 := by
  let a := 𝔼 x, f x
  have h : (𝔼 x, inner ℝ (f x) a) = ‖a‖^2 := by
    change (𝔼 x, (((innerₗ ℂ).flip a).restrictScalars ℚ≥0) (f x)) = _
    rw [← map_expect]
    exact real_inner_self_eq_norm_sq a
  change (𝔼 x, ‖f x - a‖^2) ≤ 1
  simp only [norm_sub_sq_real,expect_add_distrib,expect_sub_distrib,← mul_expect,
    Fintype.expect_const,hf,h]
  linarith only [sq_nonneg ‖a‖]

omit [Nonempty Ω] in
theorem exp_re (g : Ω → ℂ) : (𝔼 a, (g a).re) = (𝔼 a, g a).re := by
  simp [expect,NNRat.smul_def,Complex.re_sum]

omit [Nonempty Ω] in
theorem exp_bar (g : Ω → ℂ) : (𝔼 a, conj (g a)) = conj (𝔼 a, g a) := by
  simp [expect,NNRat.smul_def]

theorem shifted (z : ℂ) (f : Ω → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (𝔼 x, ‖z + center f x‖^2) ≤ ‖z‖^2 + 1 := by
  have h : (𝔼 x, inner ℝ (center f x) z) = 0 := by
    change (𝔼 x, (((innerₗ ℂ).flip z).restrictScalars ℚ≥0) (center f x)) = _
    rw [← map_expect,centered,map_zero]
  simp only [norm_add_sq_real,real_inner_comm _ z,expect_add_distrib,← mul_expect,
    Fintype.expect_const,h]
  linarith only [variance f hf]

def vector (z : Vec I) (f : I → Ω → ℂ) (x : I → Ω) : Vec I :=
  fun i => z i + center (f i) (x i)

theorem offdiag (z : Vec I) (f : I → Ω → ℂ) {i j : I} (hn : i ≠ j) :
    (𝔼 x, (vector z f x i * conj (vector z f x j)).re) = (z i * conj (z j)).re ∧
    (𝔼 x, (vector z f x i * vector z f x j).re) = (z i * z j).re := by
  constructor <;> rw [replace i] <;>
    simp only [vector,Function.update_self,Function.update_of_ne hn.symm,exp_re,
      ← expect_mul,expect_add_distrib,Fintype.expect_const,centered,add_zero] <;>
    rw [replace j] <;>
    simp only [Function.update_self,← mul_expect,exp_bar,add_zero,
      expect_add_distrib,Fintype.expect_const,centered]

theorem diag (z : Vec I) (f : I → Ω → ℂ) (hf : ∀ i x, ‖f i x‖ = 1) (i : I) :
    (𝔼 x, ‖vector z f x i‖^2) ≤ ‖z i‖^2 + 1 := by
  rw [replace i]
  simpa [vector] using (shifted (z i) (f i) (hf i))

end Erdos137.Relative.Joint.Noise
#print axioms Erdos137.Relative.Joint.Noise.offdiag
#print axioms Erdos137.Relative.Joint.Noise.diag
