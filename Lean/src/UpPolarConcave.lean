import UpPolarTotals
import UpTensorMix
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone ProbeCalculus
open Finset NumberField
open scoped Classical BigOperators
noncomputable section
variable {K X I : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype I] {A : Env X} (P : WindowPrice.System K)
  (U : Test K A) (cmd : I → Cmd K A) (d : I → ℝ)
  {n : ℕ} (j : I → Fin n)

def forwardTest (x : Fin n → ℝ) := U + ∑ i, Test.run (cmd i) (d i + x (j i))

theorem mainBill_mix (g J x y : Fin n → ℝ) (l m : ℝ) :
    mainBill (l • x + m • y) g J = l * mainBill x g J + m * mainBill y g J := by
  simp only [mainBill,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

variable [Profiles]
theorem forward_concave (g J : Fin n → ℝ) {a : ℝ} (ha : 0 < a) (S H : ℝ) :
    ConcaveOn ℝ (orderedBox n H) (fun x => mainBill x g J -
      (P.C.cost (forwardTest U cmd d j x)/a - S)) := by
  refine ⟨ordered_convex,?_⟩
  intro x _ y _ l m hl hm he
  have h : Test.Mix l m (forwardTest U cmd d j x) (forwardTest U cmd d j y)
      (forwardTest U cmd d j (l • x + m • y)) := by
    refine Test.Mix.add ?_ (Test.Mix.sum fun i _ => .run ?_)
    · convert Test.Mix.refl U m using 1
      linarith
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [congrArg (fun t => t*d i) he]
  simp only [mainBill_mix, smul_eq_mul]
  have h₁ := div_le_div_of_nonneg_right (P.C_mix hl hm h) ha.le
  rw [add_div,mul_div_assoc,mul_div_assoc] at h₁
  linarith [congrArg (fun t => t*S) he]

omit [Profiles] in
theorem concave_average {L : Type} [Fintype L] (D : L → (Fin n → ℝ) → ℝ)
    {H : ℝ} (hc : ∀ l, ConcaveOn ℝ (orderedBox n H) (D l)) :
    ConcaveOn ℝ (orderedBox n H) (fun x => 𝔼 l, D l x) := by
  refine ⟨ordered_convex,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul,mul_expect,← expect_add_distrib]
  exact expect_le_expect fun l _ => (hc l).2 hx hy ha hb hab

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.forward_concave
#print axioms Erdos137.Calibration.concave_average
