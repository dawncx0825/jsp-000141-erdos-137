import PricePrismMark
import NeutralRule
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (g : Gal(E/F)) (f : Flag F) (z : Fin 2 → 𝓞 E)

omit [NumberField E] in
theorem flag_unimod : (Matrix.of (f.coeff E)).det = 1 := by
  change ((RingOfIntegers.mapRingHom (algebraMap F E)).mapMatrix f.mat).det = 1
  rw [← RingHom.map_det,f.det,map_one]

omit [NumberField E] in
theorem twist_flag (i j : Fin 2) : twist g (f.coeff E i j) = f.coeff E i j := by
  apply Subtype.ext
  exact AlgEquiv.commutes g.symm (f.mat i j:F)

omit [NumberField E] in
theorem flag_top :
    (integralMark g z * (Matrix.of (f.coeff E)).adjugate) 0 0 = twist g (f.hotVal z) ∧
    (integralMark g z * (Matrix.of (f.coeff E)).adjugate) 0 1 = twist g (f.coldVal z) := by
  let G := RingOfIntegers.mapRingHom g.symm.toRingEquiv.toRingHom
  have hh (i j) : G (f.coeff E i j) = f.coeff E i j := twist_flag g f i j
  rw [adjugate_fin_two]
  constructor
  · change _ = G (z 0 * f.coeff E 1 1 - z 1 * f.coeff E 1 0)
    simp [Matrix.mul_apply,Fin.sum_univ_two,integralMark,map_mul,hh,sub_eq_add_neg]
    rfl
  change _ = G (f.coeff E 0 0 * z 1 - f.coeff E 0 1 * z 0)
  simp [Matrix.mul_apply,Fin.sum_univ_two,integralMark,map_mul,hh,sub_eq_add_neg]
  change -(G (z 0) * f.coeff E 0 1) + G (z 1) * f.coeff E 0 0 = _
  ring

variable (v : FinPlace E) (P : Prism v.resPrime E) (χ : ℂ_[v.resPrime]) (n : ℕ)

def flagMark := P.of.mapMatrix (integralMark g z * (Matrix.of (f.coeff E)).adjugate) *
    !![P.teich 0 χ,0;0,1]

def flagMatrix (E : Type) [Field E] [Algebra F E] (f : Flag F) (n : ℕ) :=
  rho n (Matrix.of (f.coeff E))

theorem flagMark_det : (flagMark g f z v P χ).det = P.of (twist g (z 0))*P.teich 0 χ := by
  rw [flagMark,det_mul,← RingHom.map_det,det_mul,det_adjugate,flag_unimod]
  simp [det_fin_two,integralMark]

theorem flagMark_top :
    flagMark g f z v P χ 0 0 = P.of (twist g (f.hotVal z)) * P.teich 0 χ ∧
    flagMark g f z v P χ 0 1 = P.of (twist g (f.coldVal z)) := by
  constructor <;> rw [flagMark,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [RingHom.mapMatrix_apply,
    (flag_top g f z).1,(flag_top g f z).2]

theorem flagMatrix_det :
    (P.of.mapMatrix (flagMatrix E f n)).det = 1 := by
  rw [← RingHom.map_det,flagMatrix,rho_det,flag_unimod,one_pow,map_one]

theorem flagMatrix_adjugate :
    (P.of.mapMatrix (flagMatrix E f n)).adjugate =
      P.of.mapMatrix (rho n (Matrix.of (f.coeff E)).adjugate) := by
  let M := P.of.mapMatrix (flagMatrix E f n)
  let U := P.of.mapMatrix (rho n (Matrix.of (f.coeff E)).adjugate)
  have hu : M * U = 1 := by
    unfold M U flagMatrix
    rw [← map_mul,← rho_mul,mul_adjugate,flag_unimod,one_smul,rho_one,map_one]
  change M.adjugate = U
  have hd : M.det = 1 := flagMatrix_det f v P n
  calc
    M.adjugate = M.adjugate * (M * U) := by rw [hu,Matrix.mul_one]
    _ = U := by rw [← Matrix.mul_assoc,adjugate_mul,hd,one_smul,Matrix.one_mul]

theorem flagMark_rho :
    rho n (flagMark g f z v P χ) =
      P.of.mapMatrix (rho n (integralMark g z)) *
        (P.of.mapMatrix (flagMatrix E f n)).adjugate *
          diagonal (fun i : Fin (n+1) => P.teich 0 χ ^i.val) := by
  rw [flagMark,rho_mul,← rho_map,rho_mul,map_mul,flagMatrix_adjugate,rho_diagonal]
  simp

end
end Erdos137.Price
#print axioms Erdos137.Price.flagMark_top
