import ScalarDirect
import ScalarVolume

/- On each active level, pull a basis across a single operation
by an endomorphism of determinant ±1. These maps belong to the
level itself and do not require a choice of metric. -/
namespace Erdos137.Scalar
open Module LinearMap Submodule
noncomputable section
variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def pairIso (L : Submodule K U) (M : Submodule K V) : (L × M) ≃ₗ[K] L.prod M where
  toFun x := ⟨(x.1,x.2),x.1.property,x.2.property⟩
  invFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairEnd (L : Submodule K U) (M : Submodule K V) (P : Module.End K (L × M)) :
    Module.End K (L.prod M) :=
  (pairIso L M).toLinearMap.comp (P.comp (pairIso L M).symm.toLinearMap)

theorem pair_det (L : Submodule K U) (M : Submodule K V) (P : Module.End K (L × M)) :
    LinearMap.det (pairEnd L M P) = LinearMap.det P := LinearMap.det_conj P (pairIso L M)

def shearY (T : U →ₗ[K] V) : Module.End K (U × V) :=
  (LinearMap.fst K U V).prod (T.comp (LinearMap.fst K U V) + LinearMap.snd K U V)

theorem shearY_det (T : U →ₗ[K] V) : LinearMap.det (shearY T) ^ 2 = 1 := by
  let g := (LinearMap.fst K U V).prod (-(LinearMap.snd K U V))
  have hg : LinearMap.det g ^ 2 = 1 := invol_det _ (by rintro ⟨x,y⟩; simp [g])
  have hf : LinearMap.det ((shearY T).comp g) ^ 2 = 1 := invol_det _ (by
    rintro ⟨x,y⟩
    simp [g,shearY])
  rw [det_comp,mul_pow,hg,mul_one] at hf
  exact hf

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem unit_y (P : Module.End K U) (hP : LinearMap.det P ^ 2 = 1)
    (T : U →ₗ[K] V) : LinearMap.det ((shearY T).comp (P.prodMap LinearMap.id)) ^ 2 = 1 := by
  rw [det_comp,det_prodMap,det_id,mul_one,mul_pow,shearY_det,hP,one_mul]

theorem unit_x (P : Module.End K U) (hP : LinearMap.det P ^ 2 = 1)
    (T : V →ₗ[K] U) : LinearMap.det ((shear T).comp (P.prodMap LinearMap.id)) ^ 2 = 1 := by
  rw [det_comp,det_prodMap,det_id,mul_one,mul_pow,shear_det,hP,one_mul]

namespace Chain
variable {S : Type} (A : Chain K V S) (s : S)

omit [FiniteDimensional K V] in
theorem lift_aux (M : Submodule K V) (hm : M ≤ A.output s) :
    ∃ T : M →ₗ[K] A.input s, ∀ y, (T y).val ∈ A.P ∧ A.read (T y).val = y.val := by
  let R := (A.read.comp (A.P ⊓ A.input s).subtype).codRestrict (A.output s)
    (fun x => ⟨x.val,x.property,rfl⟩)
  have hR : LinearMap.range R = ⊤ := by
    apply range_eq_top.mpr
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨T,hT⟩ := R.exists_rightInverse_of_surjective hR
  let i := Submodule.inclusion (show A.P ⊓ A.input s ≤ A.input s from inf_le_right)
  refine ⟨i.comp (T.comp (Submodule.inclusion hm)),fun y => ⟨(T _).property.1,?_⟩⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hT (Submodule.inclusion hm y))

omit [FiniteDimensional K V] in
theorem drop_aux (M : Submodule K V) (hm : A.output s ≤ M) :
    ∃ T : A.input s →ₗ[K] M, ∀ x, x.val ∈ A.P → (T x).val = A.read x.val := by
  obtain ⟨D,hD⟩ := Submodule.exists_isCompl M
  refine ⟨(M.projectionOnto D hD).comp (A.read.comp (A.input s).subtype),?_⟩
  intro x hx
  exact congrArg Subtype.val (M.projectionOnto_apply_of_mem_left hD
    (hm (show A.read x.val ∈ A.output s from ⟨x.val,⟨hx,x.property⟩,rfl⟩)))

end Chain
end
end Erdos137.Scalar
