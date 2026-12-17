import UpStablePull
import UpLattice

namespace Erdos137.Up
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.Quadratic
open NumberField Finset Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box)
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {u : E} (hu : u^2 = 3)

theorem unique_hit {x y : E} (hne : x ≠ 0 ∨ y ≠ 0) {j k : Fin 12}
    (hj : incident (embed hu) sq_root x y j)
    (hk : incident (embed hu) sq_root x y k) : j = k := by
  let ι := Classical.arbitrary (E →+* ℂ)
  let f := ι.comp (embed hu)
  let z := (f root + Complex.I)/2
  have hr : (f root)^2 = 3 := by rw [← map_pow,sq_root,map_ofNat]
  have hz : z^2 - f root*z+1 = 0 := by
    unfold z
    linear_combination -hr/4 + Complex.I_sq/4
  have hm : ι x ≠ 0 ∨ ι y ≠ 0 := hne.imp
    ((map_ne_zero_iff ι ι.injective).mpr) ((map_ne_zero_iff ι ι.injective).mpr)
  apply unique_direction f sq_root (Erdos364.Directions.primitive (by norm_num) (by norm_num) hr hz) hz hm
  · simpa only [incident,f,RingHom.comp_apply,map_sub,map_mul,map_zero] using congrArg ι hj
  · simpa only [incident,f,RingHom.comp_apply,map_sub,map_mul,map_zero] using congrArg ι hk

variable {r : 𝓞 F} (hr : r^2=3) (a : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (φ : Gal(E/ℚ)) (D : Band) (x : Row E)

theorem hit_dir (v : FinPlace E) (hv : v.resPrime.val^2 ∣ a)
    (hu' : (algebraMap F E (r:F))^2 = 3)
    (h : lineTest ((Neutral.flagBox φ (mixedFlag a r hr q i v) D).b 0) x = 0) :
    incident (embed hu') sq_root (φ.symm (x 0)) (φ.symm (x 1)) (i v.mathlib) := by
  obtain ⟨h₀,h₁⟩ := mixedFlag_alpha a hr q i v hv hu'
  let f := mixedFlag a r hr q i v
  change φ (f.α E 0) * x 1 - φ (f.α E 1) * x 0 = 0 at h
  change f.α E 0 = _ at h₀
  change f.α E 1 = _ at h₁
  change φ.symm (x 0) * embed hu' (basis (i v.mathlib)).y -
    φ.symm (x 1) * embed hu' (basis (i v.mathlib)).x = 0
  rw [← h₀,← h₁]
  apply φ.injective
  simp only [map_sub,map_mul,AlgEquiv.apply_symm_apply,map_zero]
  linear_combination -h

end
end Erdos137.Up
#print axioms Erdos137.Up.unique_hit
#print axioms Erdos137.Up.hit_dir
