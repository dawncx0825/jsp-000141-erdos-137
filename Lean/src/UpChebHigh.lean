import UpChebShort
import UpChebJointLaw
import UpChebFlagPower
namespace Erdos137.PrimeSplit
open NumberField Filter Real Finset Matrix Erdos137.Up Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box prime_log_pos)
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] (φ : Gal(E/ℚ)) {t : ℝ} (m : Mesh t)
  (A : ↥m.s → ℕ) (B : Gal(E/ℚ) → ↥m.s → ℕ) (y : Gal(E/F) → E)
  (S : Finset (FinPlace E)) (fl : FinPlace E → Erdos364.Relative.Flag F) (n : ℕ)

def highBand (rate : ℝ) (D : Band) :=
  ∃ U : Matrix (Fin (n+1)) (Fin (n+1)) E, U.det ≠ 0 ∧
    (∀ v ∈ S, flagsAt φ fl D n v U) ∧
    (∀ v ∉ S, hot φ m A B y D n v U) ∧
    ∀ v : InfinitePlace E, ∀ i j u, D.lo ≤ u → u ≤ D.hi → v (U i j) ≤ exp (-(rate*u))

local notation "r₀" => allRate m B E
local notation "r₁" => halfRate m A E Gal(E/F)

theorem high_of_rows {η ε : ℝ} (he : (n+1:ℝ)*ε ≤ η/2)
    (hp : 0 < η) (D : Band) (hl : n*log 2 ≤ η/2*D.lo)
    (hx : spansAt (allowed φ m A y S fl (r₁-ε)) D)
    (hz : ∃ z, z ≠ 0 ∧ permitted m (target (F:=ℚ) φ) B S (r₀-ε) D z) :
    highBand φ m A B y S fl n (r₀+n*r₁-η) D := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨liftRows n (Matrix.of X) z,lift_independent n z X hz,
    fun v => flag_lift φ m A B y S fl _ _ D n (Matrix.of X) z v hX hz',
    fun v => hot_lift φ m A B y S fl _ _ D n (Matrix.of X) z v hX hz',?_⟩
  intro v i j u hu hu'
  apply (height_lift φ m A B y S fl _ _ D n (Matrix.of X) z hX hz' v i j u hu hu').trans
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right he (D.pos.le.trans hu),
    mul_le_mul_of_nonneg_left hu (half_pos hp).le]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.high_of_rows
