import UpChebAgree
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

theorem scalar_height {g : Gal(E/F)} {j : ↥m.s}
    (hz : permitted m σ B S c D z) (hv : v ∉ S)
    (hg : frob v = target φ g) (hj : inRange (m.band j) D v.resPrime) :
    v.abv z ≤ exp (B (g.restrictScalars ℚ) j * log v.resPrime.val) := by
  rcases hz.2.1 v hv with h|⟨u,l,hu,hl,h⟩
  · exact h.trans (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le))
  have he : g.restrictScalars ℚ = u := target_inj φ
    (show σ (g.restrictScalars ℚ) = σ u from hg.symm.trans hu)
  have hjl := unique_range m D hj hl
  subst u l
  exact h

theorem std_height (hx : ∀ i, Box.std.Contains v (X i))
    (Z : ℝ) (hz : v.abv z ≤ exp Z) :
    ∀ i j, v.abv (liftRows n X z i j) ≤ exp Z := by
  intro i j
  have hr := rho_limits v.abv 0 0 0 (sumCost_fin v) n X
    (fun k => by simpa using Box.integral_std v (hx k) 0)
    (fun k => by simpa using Box.integral_std v (hx k) 1) i j
  simp only [mul_zero,add_zero,exp_zero] at hr
  rw [liftRows,Matrix.smul_apply,smul_eq_mul,map_mul]
  exact (mul_le_of_le_one_right (v.abv.nonneg _) hr).trans hz

def hot (U : Matrix (Fin (n+1)) (Fin (n+1)) E) : Prop :=
  (∀ i j, v.abv (U i j) ≤ 1) ∨
  (∃ (g : Gal(E/ℚ)) (l : ↥m.s), frob v = σ g ∧ inRange (m.band l) D v.resPrime ∧
    ∀ i j, v.abv (U i j) ≤ exp (B g l * log v.resPrime.val)) ∨
  ∃ (g : Gal(E/F)) (l : ↥m.s), frob v = target φ g ∧ inRange (m.band l) D v.resPrime ∧
    v.abv (y g) ≤ 1 ∧ ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
      U = P * rho n !![1,y g;0,1] ∧ ∀ i j, v.abv (P i j) ≤
        exp (((B (g.restrictScalars ℚ) l:ℝ) + j.val * A l)*log v.resPrime.val)

theorem hot_lift (hx : ∀ i, allowed φ m A y S fl d D (X i))
    (hz : permitted m σ B S c D z) (hv : v ∉ S) :
    hot φ m A B y D n v (liftRows n X z) := by
  rcases both_rows φ m A y S fl d D X hx hv with h|⟨g,j,hg,hj,hy,h⟩
  · rcases hz.2.1 v hv with h₀|⟨g,j,hg,hj,h₀⟩
    · left
      simpa using std_height n X z v h 0 (by simpa using h₀)
    exact Or.inr (Or.inl ⟨g,j,hg,hj,std_height n X z v h _ h₀⟩)
  obtain ⟨P,hP,hv'⟩ := from_box n X z v _ h _ (scalar_height φ m B S c D z v hz hv hg hj)
  refine Or.inr (Or.inr ⟨g,j,hg,hj,hy,P,hP,fun k l => ?_⟩)
  refine (hv' k l).trans (exp_le_exp.mpr ?_)
  simp only [resonance,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.hot_lift
