import PriceOldBand
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] {A : Env X}
  {I : Sector} {x : X → 𝓞 E} {v : FinPlace E} {κ H T : ℝ} {D B : Band}
  [IsGalois ℚ E] 
open Erdos137.Scalar.Frame.Cold.Prior

theorem old_gain (lower : Lower E) (hk : 0 < κ) (hu : v.abv (discr E) = 1)
    (hT : κ * log v.resPrime.val ≤ D.lo * T)
    (hc : ∀ r : ℝ, v.resPrime.val * r ∈ D → r ∈ B)
    (hH : κ * log v.resPrime.val ≤ D.lo * H) (hh : 0 ≤ H)
    {y : X → 𝓞 E} (hx : A.Typed I x) (hy : A.Typed I y)
    (hxy : ∀ u, x u = OAI.NumberTheory.Beal.frob v • y u) :
    WarmUB v κ (Test.win (Win.marker I x hx) D H) (Test.win (Win.marker I y hy) B T)
      (I.mass * (D.len * H - κ * log v.resPrime.val * D.width)) := by
  intro L
  rw [Test.read_win,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,
    Win.slope_one (w:=Win.marker _ _ _) rfl]
  refine (old_fee (Win.marker I x hx) L hH hh).mono le_rfl
    (Read.le_iff.mpr fun W z hz => ?_)
  have ha := hz.assigns
  simp only [Win.sees_read,ha,true_and,Band.lid_zero,Win.marker] at hz ⊢
  simp only [hxy]
  exact old_profile lower hk hu hT hc hz

end
end Erdos137.Price
#print axioms Erdos137.Price.old_gain
