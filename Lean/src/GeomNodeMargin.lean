import GeomNodeNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/- A fixed node has a uniform positive margin. The sup sphere is
   used only for compactness. All contraction estimates are Euclidean. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset Metric
variable {I : Type} [Fintype I]

@[simp] theorem size_zero : size (0 : Vec I) = 0 := by simp [size]
@[simp] theorem size_neg (x : Vec I) : size (-x) = size x := by rw [size,energy_neg]; rfl

theorem size_smul (t : ℂ) (x : Vec I) : size (t • x) = ‖t‖ * size x := by
  simp only [size,energy,dot_bar,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow, ← mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

@[fun_prop] theorem continuous_size : Continuous (size : Vec I → ℝ) := by
  change Continuous (fun x : Vec I => size x)
  simp only [size,energy,dot_bar]
  fun_prop

theorem strict_size {Z : Mat I} (h : Strict Z) {x : Vec I} (hx : x ≠ 0) :
    size (run Z x) < size x := by
  exact Real.sqrt_lt_sqrt (energy_nonneg _) (contract h _ hx)

theorem size_le {Z : Mat I} (h : Strict Z) (x : Vec I) :
    size (run Z x) ≤ size x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (strict_size h hx).le

theorem Strict.margin {Z : Mat I} (h : Strict Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Margin Z ρ := by
  let s := sphere (0 : Vec I) 1
  have compact : IsCompact s := isCompact_sphere _ _
  have hs (x : Vec I) (hx : x ∈ s) : x ≠ 0 := by
    rintro rfl
    simp [s] at hx
  let f := fun x : Vec I => size (run Z x) / size x
  have cont : ContinuousOn f s :=
    (continuous_size.comp (run Z).continuous_of_finiteDimensional).continuousOn.div
      continuous_size.continuousOn (fun x hx => (size_pos (hs x hx)).ne')
  have aux : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ s, f x ≤ r := by
    by_cases he : s.Nonempty
    · obtain ⟨x,hx,hm⟩ := compact.exists_isMaxOn he cont
      refine ⟨f x, div_nonneg (size_nonneg _) (size_nonneg _),
        (div_lt_one (size_pos (hs x hx))).mpr (strict_size h (hs x hx)), fun y hy => hm hy⟩
    exact ⟨0,le_rfl,zero_lt_one,fun x hx => False.elim (he ⟨x,hx⟩)⟩
  obtain ⟨r,hr,hr',hm⟩ := aux
  refine ⟨1-r,sub_pos.mpr hr',sub_le_self _ hr,fun x => ?_⟩
  rw [sub_sub_cancel]
  by_cases hx : x = 0
  · simp [hx]
  let t := ((‖x‖ : ℂ))⁻¹
  have ht : 0 < ‖t‖ := by simp [t, hx, norm_pos_iff]
  have he : t • x ∈ s := by
    simp [s,t,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hl := (div_le_iff₀ (size_pos (hs _ he))).mp (hm _ he)
  rw [map_smul, size_smul, size_smul, mul_left_comm r] at hl
  exact le_of_mul_le_mul_left hl ht

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Strict.margin
