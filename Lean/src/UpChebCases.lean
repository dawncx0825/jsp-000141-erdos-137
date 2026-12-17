import UpTapShear
import UpChebJointLaw
import UpTapLane
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

open NeutralSubstitution (cooling denominators mem_denominators prime_pos prime_log_pos)
open Erdos137.PrimeSplit
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
    [IsGalois ℚ E] [Profiles] {κ a δ : ℝ} (hk : 0 < κ)
    {D B₀ : Band} {L : ScaledModel v κ} [L.WindowLaws]
    (N : Test E A) {t : ℝ} (m : Mesh t)
    (B : Gal(E/ℚ) → ↥m.s → ℕ) (C : ↥m.s → ℕ)
    {n : ℕ} (Y : Bundle E (Fin (n+1)) A)
    (z : Fin 2 → 𝓞 E) (u : E)

theorem hit {p : Nat.Primes} {B : Band} (h : inRange B D p) :
    p ∈ denominators B D := mem_denominators.mpr
  ⟨(le_div_iff₀' (prime_pos p)).mp h.1,(div_lt_iff₀' (prime_pos p)).mp h.2⟩

def indexOrder (n : ℕ) (g : Gal(E/F)) (l : ↥m.s) (j : Fin (n+1)) : ℕ :=
  B (g.restrictScalars ℚ) l + j.val*C l

def unitMark (F : Type) [Field F] [NumberField F] [Algebra F E] (v : FinPlace E)
    (z : Fin 2 → 𝓞 E) : Prop :=
  ∀ σ : Gal(E/ℚ), ∀ g : Gal(E/F), v.abv (σ (Relative.twist g (z 0))) = 1

theorem selected {U : Matrix (Fin (n+1)) (Fin (n+1)) E}
    (hz : unitMark F v z) (hu : (z 1:E) = (z 0:E)*u)
    (g : Gal(E/F)) (l : ↥m.s)
    (h : ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
      U = P * rho n !![1,σ (g.symm u);0,1] ∧ ∀ i j, v.abv (P i j) ≤
        exp (((B (g.restrictScalars ℚ) l:ℝ) + j.val*C l)*log v.resPrime.val)) :
    ∃ Q : Matrix (Fin (n+1)) (Fin (n+1)) E, U = Q * conjugate σ (rho n (integralMark g z)) ∧
      ∀ i j, v.abv (Q i j) ≤ exp ((indexOrder m B C n g l j:ℝ)*log v.resPrime.val) := by
  obtain ⟨P,rfl,hP⟩ := h
  exact change_basis σ v P (fun i j => by simpa [indexOrder] using hP i j)
    (fun i => σ (Relative.twist g (z 0)) ^ i.val) (fun i => by rw [map_pow,hz,one_pow])
    (mark_rows σ g z u hu n)

theorem uniformly {U : Matrix (Fin (n+1)) (Fin (n+1)) E}
    (g : Gal(E/F)) (l : ↥m.s) (h : v.abv (σ (g.symm u)) ≤ 1)
    (hb : ∀ i j, v.abv (U i j) ≤ exp (B (g.restrictScalars ℚ) l*log v.resPrime.val)) :
    ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
      U = P * rho n !![1,σ (g.symm u);0,1] ∧ ∀ i j, v.abv (P i j) ≤
        exp (((B (g.restrictScalars ℚ) l:ℝ) + j.val*C l)*log v.resPrime.val) := by
  obtain ⟨P,he,hP⟩ := shear v n _ h U _ (exp_pos _).le hb
  refine ⟨P,he,fun i j => (hP i j).trans (exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (prime_log_pos _).le

end
end Erdos137.Taps
#print axioms Erdos137.Taps.selected
#print axioms Erdos137.Taps.uniformly
