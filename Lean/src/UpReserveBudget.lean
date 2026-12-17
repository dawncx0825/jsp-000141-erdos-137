import UpReserveWarm
import UpReserveSlide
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

open Erdos137.Calibration

theorem prefix_total (hk : 0 < κ) (hr : 0 < scale) (ht : T.Pure) (U : Finset (FinPlace E)) :
    ∑ v ∈ U, v.place.weight * prefixGap W v κ scale T hz d₀ H s m ≤
      (∑ v ∈ U, v.place.weight) *
      ((W.C.cost T + allotment c d₀ β E H s m - W.C.cost (advance T hz H m)) / scale) +
      κ * T.fee / scale := by
  have h := W.pf_pure hk U (advance_pure T hz H m ht)
  rw [advance_fee] at h
  refine le_trans ?_ (add_le_add_right (div_le_div_of_nonneg_right h hr.le) _)
  rw [sum_mul,sum_div,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  unfold prefixGap advance allotment
  dsimp only
  ring

theorem prefix_step (hk : 0 < κ) (hr : 0 < scale) (ht : T.Pure) (U : Finset (FinPlace E))
    {x y τ : ℝ}
    (hb : (W.C.cost T + allotment c d₀ β E H s m - W.C.cost (advance T hz H m)) / scale ≤ x-y)
    (hf : κ * T.fee ≤ τ * scale) :
    ∑ v ∈ U, v.place.weight * prefixGap W v κ scale T hz d₀ H s m ≤
      (∑ v ∈ U, v.place.weight) * x - (∑ v ∈ U, v.place.weight) * y + τ := by
  rw [← mul_sub]
  exact (prefix_total W T hz d₀ H s m hk hr ht U).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (sum_nonneg fun v _ => v.place.weight_pos.le))
      ((div_le_iff₀ hr).mpr hf))

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_step
