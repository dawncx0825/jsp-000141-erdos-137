import UpPolarPadded
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus NumberField Finset Filter Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical BigOperators
noncomputable section
variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    [Finite Y] [Nonempty Y] {B : Env Y} {n : ℕ} {I : Type} [Fintype I]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)


open Matrix
namespace RowProgram
variable (P : RowProgram K A B n I) (S : Test K A) (T : Test K B)


/-- The paired baseline is the sum of the two original baselines.
The comparison is one-sided, so nonnegative jet debits on the
completed matrix need not be computed exactly. -/
theorem rear_loss [Profiles] (W : WindowPrice.System K)
    {a top : ℝ} (ha : 0 < a) (hd : ∀ i, DepthRange (P.d i) top P.r)
    (h : Fin n → ℝ) (H : ℝ) (U : (K →+* ℂ) → Fin n → ℝ)
    (J : Fin (n+n) → ℝ) (Q : Fin n → ℝ) (b τ : ℝ)
    (hb : mainBill (opposite h H) (rowRate (dual P.Q P.M) (fun σ => doubled (U σ)) b) J ≤
      rearBill H h (rowRate P.M U b) Q + τ) :
    W.C.cost (P.reverse S T)/a - (W.C.cost S/a + W.C.cost T/a) -
      rearBill H h (rowRate P.M U b) Q ≤
    (W.C.cost (P.padded S T)/a - W.C.cost (pairedTest S T)/a -
      mainBill (opposite h H) (rowRate (dual P.Q P.M) (fun σ => doubled (U σ)) b) J) + τ := by
  have hcost := div_le_div_of_nonneg_right
    ((P.reverse_le S T W hd).trans (P.completed_le S T W)) ha.le
  rw [paired_cost S T W,add_div]
  linarith only [hb,hcost]

end RowProgram

theorem rear_average {D : Type} [Fintype D] [Nonempty D]
    (R X Y : D → ℝ) (g : D → Fin n → ℝ) (Q h : Fin n → ℝ)
    (H : ℝ) (Δ : D → ℝ) {τ η ε : ℝ}
    (hh : ∀ l, R l - (X l + Y l) - rearBill H h (g l) Q ≤ Δ l + τ)
    (hΔ : (𝔼 l, Δ l) ≤ η) (hε : η + τ ≤ ε) :
    (𝔼 l, (R l - (X l + Y l) - rearBill H h (g l) Q)) ≤ ε := by
  have hu := expect_le_expect (s:=univ) fun l _ => hh l
  rw [expect_add_distrib,expect_const univ_nonempty] at hu
  exact hu.trans ((add_le_add hΔ le_rfl).trans hε)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowProgram.rear_loss
#print axioms Erdos137.Calibration.rear_average
