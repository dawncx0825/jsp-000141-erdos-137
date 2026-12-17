import PriceGround
import UpReserveWarm

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X Z : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J β : Type} [Fintype J] [Fintype β] {c : J → Cut} {z : J → Z → β → 𝓞 E}


variable (W : WindowPrice.System E) (v : FinPlace E) {κ scale : ℝ}
    (T : Test E B) (hz : ∀ j, B.Typed (c j).I (z j)) (d₀ : J → ℝ)
    (H : ℝ) (s m : ℕ)



variable {u : FinPlace E} (L : ScaledModel u κ)

theorem advance_le (h : s ∣ m) :
    (∑ i, stamp (hz i) H s).read L ≤ (∑ i, stamp (hz i) H m).read L := by
  rw [Test.read_sum,Test.read_sum]
  refine Finset.sup_mono_fun fun j _ => Read.le_iff.mpr fun W y hy => ?_
  refine (stamp_iff _ hy.assigns _ _).mpr fun k => ?_
  exact ((stamp_iff _ hy.assigns _ _).mp hy k).dvd h

theorem advance_read (h : s ∣ m) :
    (advance (T + footing hz d₀ H s) hz H m).read L = (T + footing hz d₀ H m).read L := by
  simp only [advance,footing,Test.read_add]
  rw [sup_assoc,sup_assoc,sup_eq_right.mpr (advance_le hz H s m L h)]

theorem advance_cost (h : s ∣ m) :
    W.C.cost (advance (T + footing hz d₀ H s) hz H m) = W.C.cost (T + footing hz d₀ H m) :=
  W.C_transfer.cost_congr fun L => advance_read T hz d₀ H s m L h

omit [NumberField E] [Finite Z] [Nonempty Z] in
theorem footing_taps : (footing hz d₀ H s).Taps := by
  simp [footing,stamp,Test.Taps]

end
end Erdos137.Price
#print axioms Erdos137.Price.advance_cost
#print axioms Erdos137.Price.footing_taps

