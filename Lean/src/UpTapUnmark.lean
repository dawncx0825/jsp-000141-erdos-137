import UpTapLetters
import PriceDenom
namespace Erdos137.Taps
open Erdos137.Scalar Erdos137.Relative Erdos137.Scalar.Frame.Clear
open NumberField Finset Matrix
open scoped Classical
noncomputable section
variable {E F J : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] (g : Gal(E/F)) (z : Fin 2 → 𝓞 E) {n : ℕ}

def mainForm (J : Type) (x : Fin (n+1) → 𝓞 E) : Fin (n+1) ⊕ J → 𝓞 E :=
  Sum.elim x (fun _ => 0)

theorem mark_det_unit (hz : (z 0:E) ≠ 0) :
    IsUnit (((algebraMap (𝓞 E) E).mapMatrix (rho n (integralMark g z))).det) := by
  rw [← RingHom.map_det,rho_det,det_fin_two]
  change IsUnit (algebraMap (𝓞 E) E ((twist g (z 0) * 1 - twist g (z 1) * 0)^(n*(n+1)/2)))
  rw [mul_one,mul_zero,sub_zero,map_pow,isUnit_iff_ne_zero]
  exact pow_ne_zero _ ((map_ne_zero g.symm).mpr hz)

theorem unmark (hz : (z 0:E) ≠ 0) (S : Submodule E (Fin (n+1) ⊕ J → E))
    (ha : ∀ i, liftRows (algebraMap (𝓞 E) E)
      (mainForm J (rho n (integralMark g z) i)) ∈ S) (i : Fin (n+1)) :
    liftRows (algebraMap (𝓞 E) E) (mainForm J ((1 : Matrix _ _ (𝓞 E)) i)) ∈ S := by
  let M := (algebraMap (𝓞 E) E).mapMatrix (rho n (integralMark g z))
  have hh : M⁻¹ * M = 1 := nonsing_inv_mul M (mark_det_unit g z hz)
  have hs := S.sum_mem (t:=univ) fun j _ => S.smul_mem (M⁻¹ i j) (ha j)
  convert hs using 1
  ext b
  cases b with
  | inl b =>
    have he := congrArg (fun R : Matrix _ _ E => R i b) hh
    change algebraMap (𝓞 E) E ((1 : Matrix _ _ (𝓞 E)) i b) = _
    rw [Matrix.one_apply,apply_ite (algebraMap (𝓞 E) E),map_zero,map_one]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Matrix.mul_apply,Matrix.one_apply] at he
    exact he.symm
  | inr b => simp [liftRows,mainForm,Finset.sum_apply]

end
end Erdos137.Taps
#print axioms Erdos137.Taps.unmark
