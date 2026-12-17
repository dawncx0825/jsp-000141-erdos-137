import UpChebLaw
import UpChebScalarRows
import UpPowerBox
namespace Erdos137.PrimeSplit
open NumberField Filter Real Finset Matrix Erdos137.Up Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box prime_log_pos)
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] (φ : Gal(E/ℚ)) {t : ℝ} (m : Mesh t)
  (A : ↥m.s → ℕ) (B : Gal(E/ℚ) → ↥m.s → ℕ) (y : Gal(E/F) → E)
  (S : Finset (FinPlace E)) (fl : FinPlace E → Erdos364.Relative.Flag F)
  (d c : ℝ) (D : Band) (n : ℕ)
  (X : Matrix (Fin 2) (Fin 2) E) (z : E) (v : FinPlace E)

local notation "σ" => target (F:=ℚ) φ

def flagsAt (U : Matrix (Fin (n+1)) (Fin (n+1)) E) :=
  ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
    U = P * rho n (Matrix.of (Neutral.image φ (fl v))) ∧
    ∀ i j, ∀ u : ℝ, D.lo ≤ u → u ≤ D.hi →
      v.abv (P i j) ≤ exp (u * ((j.val:ℝ) - n/2) * (fl v).w)

theorem flag_lift (hx : ∀ i, allowed φ m A y S fl d D (X i))
    (hz : permitted m σ B S c D z) (hv : v ∈ S) :
    flagsAt φ fl D n v (liftRows n X z) := by
  obtain ⟨P,hP,hv'⟩ := from_box n X z v (Neutral.flagBox φ (fl v) D)
    (fun i => (hx i).1 _ hv) 0 (by simpa using hz.1 v hv)
  refine ⟨P,hP,fun i j u hl hu => (hv' i j).trans (exp_le_exp.mpr ?_)⟩
  simp only [Neutral.flagBox,Neutral.flagRate,ite_true,zero_add,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  have h₀ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j.val)
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hj)
  linarith [mul_le_mul_of_nonneg_right h₀ (fl v).w_nonneg,
    mul_le_mul_of_nonneg_right h₁ (fl v).w_nonneg]

theorem height_lift (hx : ∀ i, allowed φ m A y S fl d D (X i))
    (hz : permitted m σ B S c D z)
    (w : InfinitePlace E) (i j : Fin (n+1)) (u : ℝ) (hl : D.lo ≤ u) (hu : u ≤ D.hi) :
    w (liftRows n X z i j) ≤ exp (-((c+n*d)*u)+n*log 2) := by
  refine (arch_power n X z (Place.inf w).abv (-(d*u)) (-(c*u))
    (fun a k => (hx a).2.2 w k u hl hu) (hz.2.2 w u hl hu) i j).trans ?_
  exact exp_le_exp.mpr (by linarith)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.flag_lift
#print axioms Erdos137.PrimeSplit.height_lift
