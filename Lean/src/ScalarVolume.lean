import ScalarNorm
import Mathlib.LinearAlgebra.Determinant

/- Exact level-volume calculation. Because the auxiliary space is a
full copy of V, the two levels are nested even at exterior slots.
The two output levels are the same pair in some order. Exhibit lifts
on that pair with determinant ±1, in the given levels themselves;
this works with the same metric on both copies of V, before making
the auxiliary basis approximately orthonormal. -/
namespace Erdos137.Scalar
open Module LinearMap
noncomputable section
variable {K V U W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

theorem invol_det (f : U →ₗ[K] U) (h : ∀ x, f (f x) = x) :
    LinearMap.det f ^ 2 = 1 := by
  rw [sq,← det_comp,show f.comp f = LinearMap.id from LinearMap.ext h,det_id]

def shear (T : W →ₗ[K] U) : U × W →ₗ[K] U × W :=
  ((fst K U W) + T.comp (snd K U W)).prod (snd K U W)

theorem shear_det (T : W →ₗ[K] U) : LinearMap.det (shear T) ^ 2 = 1 := by
  let g := (-(fst K U W)).prod (snd K U W)
  have hg : LinearMap.det g ^ 2 = 1 := invol_det _ (by
    rintro ⟨x,y⟩
    simp [g])
  have hf : LinearMap.det ((shear T).comp g) ^ 2 = 1 := invol_det _ (by
    rintro ⟨x,y⟩
    simp [g,shear])
  rw [det_comp,mul_pow,hg,mul_one] at hf
  exact hf

def upInside (T : U →ₗ[K] W) : U × W →ₗ[K] U × W :=
  (-(fst K U W)).prod (T.comp (fst K U W) + snd K U W)

def downOutside (T : U →ₗ[K] W) : U × W →ₗ[K] U × W :=
  (fst K U W).prod (T.comp (fst K U W) - snd K U W)

theorem upInside_det (T : U →ₗ[K] W) : LinearMap.det (upInside T) ^ 2 = 1 :=
  invol_det _ (by rintro ⟨x,y⟩; simp [upInside])

theorem downOutside_det (T : U →ₗ[K] W) : LinearMap.det (downOutside T) ^ 2 = 1 :=
  invol_det _ (by rintro ⟨x,y⟩; simp [downOutside])

/-- Increasing with L ≤ M. The main quotient is M and kernel L.
The restriction to x alone is a lift into the kernel. -/
theorem up_inside_volume (L M : Submodule K V) (h : L ≤ M) :
    ∃ f : L × M →ₗ[K] L × M, LinearMap.det f ^ 2 = 1 ∧
      (∀ x y, ((f (x,y)).1 : V)+((f (x,y)).2 : V) = (y : V)) ∧
      ∀ x, ((f (x,0)).2 : V) = (x : V) := by
  refine ⟨upInside (Submodule.inclusion h),upInside_det _,?_,?_⟩
  · intro x y
    change -(x:V)+((x:V)+(y:V)) = _
    simp
  · intro x
    change (x:V)+0 = _
    simp

/-- Increasing with M ≤ L. The main quotient is L and kernel M. -/
theorem up_outside_volume (L M : Submodule K V) (h : M ≤ L) :
    ∃ f : L × M →ₗ[K] L × M, LinearMap.det f ^ 2 = 1 ∧
      (∀ x y, ((f (x,y)).1 : V)+((f (x,y)).2 : V) = (x : V)) ∧
      ∀ y, ((f (0,y)).2 : V) = (y : V) := by
  refine ⟨shear (-Submodule.inclusion h),shear_det _,?_,fun _ => rfl⟩
  intro x y
  change (x:V) + -(y:V) + (y:V) = _
  simp

/-- Decreasing with M ≤ L. The auxiliary quotient is L and kernel M. -/
theorem down_inside_volume (L M : Submodule K V) (h : M ≤ L) :
    ∃ f : L × M →ₗ[K] L × M, LinearMap.det f ^ 2 = 1 ∧
      (∀ x y, ((f (x,y)).1 : V)-((f (x,y)).2 : V) = (x : V)) ∧
      ∀ y, ((f (0,y)).1 : V) = (y : V) := by
  refine ⟨shear (Submodule.inclusion h),shear_det _,?_,?_⟩
  · intro x y
    change (x:V) + (y:V) - (y:V) = _
    simp
  · intro y
    change (0:V) + (y:V) = _
    simp

/-- Decreasing with L ≤ M. The auxiliary quotient is M and kernel L. -/
theorem down_outside_volume (L M : Submodule K V) (h : L ≤ M) :
    ∃ f : L × M →ₗ[K] L × M, LinearMap.det f ^ 2 = 1 ∧
      (∀ x y, ((f (x,y)).1 : V)-((f (x,y)).2 : V) = (y : V)) ∧
      ∀ x, ((f (x,0)).1 : V) = (x : V) := by
  refine ⟨downOutside (Submodule.inclusion h),downOutside_det _,?_,fun _ => rfl⟩
  intro x y
  change (x:V)-((x:V)-(y:V)) = _
  simp

end
end Erdos137.Scalar
