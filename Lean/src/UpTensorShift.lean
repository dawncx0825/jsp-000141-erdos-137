import UpTensorSecant
import OAI.NumberTheory.Beal.WindowPrice.Mix

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone ProbeCalculus
open Real Finset NumberField
open scoped Classical BigOperators
noncomputable section
variable {K X I : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype I] {A : Env X} (P : WindowPrice.System K)
  (U : Test K A) (cmd : I → Cmd K A) (d : I → ℝ)

def array (x : ℝ) := U + ∑ i, Test.run (cmd i) (x + d i)

def deviation (r p b x : ℝ) := P.C.cost (array U cmd d x)/r - (p*x+b)

variable [Profiles]
theorem deviation_convex {r : ℝ} (hr : 0 < r) (p b a c : ℝ) :
    ConvexOn ℝ (Set.Icc a c) (deviation P U cmd d r p b) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ l m hl hm he
  have h : Test.Mix l m (array U cmd d x) (array U cmd d y) (array U cmd d (l*x+m*y)) := by
    refine Test.Mix.add ?_ (Test.Mix.sum fun i _ => .run ?_)
    · convert Test.Mix.refl U m using 1
      linarith
    · nlinarith [congrArg (fun t => t*d i) he]
  simp only [smul_eq_mul,deviation]
  have h₀ := P.C_mix hl hm h
  have h₁ := div_le_div_of_nonneg_right h₀ hr.le
  rw [add_div,mul_div_assoc,mul_div_assoc] at h₁
  nlinarith [congrArg (fun t => t*b) he]

theorem common_shift {r p b a c h M : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hm : ∀ x ∈ Set.Icc a c, |deviation P U cmd d r p b x| ≤ M)
    {x y : ℝ} (hx : a+h ≤ x) (hy : y ≤ c-h) (hxy : x < y) :
    |(P.C.cost (array U cmd d y)-P.C.cost (array U cmd d x))/r - p*(y-x)| ≤
      2*M/h * (y-x) := by
  have h₀ := interior (deviation_convex P U cmd d hr p b a c) hh hm hx hy hxy
  convert h₀ using 2
  unfold deviation
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.common_shift
