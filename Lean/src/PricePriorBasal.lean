import PricePriorThree
import PricePayOne
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X M : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {A : Env X} {I : Sector} {f : X → M} {H : ℝ}
  {ι β : Type} [Fintype ι] [Fintype β] {c : ι → Cut} {x : ι → X → β → 𝓞 E}
  (hx : ∀ i, A.Typed (c i).I (x i)) (d : ι → ℝ)

def basal := ∑ i, stamp (hx i) (d i) 0

omit [NumberField E] [Finite X] [Nonempty X] in
theorem basal_taps : (basal hx d).Taps := by simp [basal,stamp,Test.Taps]

theorem basal_upper (v : FinPlace E) (hf : A.Typed I f) (hH : 0 ≤ H) (ht : ∀ i, d i ≤ H)
    (F : ι → M → β → 𝓞 E) (he : ∀ i, x i = F i ∘ f) :
    WarmUB v 0 (basal hx d) 0 (rawSize I f H) := by
  intro L
  rw [basal,Test.read_zero,Test.read_sum]
  refine (literal_ub L hf hH).mono (Finset.sup_le fun i _ => Read.le_iff.mpr fun W y hy => ?_) le_rfl
  have ha := hy.assigns
  have hp := (World.sees_tap.mp hy).2
  refine (stamp_iff _ ha _ _).mpr fun j => ?_
  have hr := ha.typed (.of_forall fun _ => (hx i).post (fun r => r j))
  have hr' := ha.zero.map (fun _ a => x i a j)
  refine (World.hasTapMod_of_at (c:=c i) (m:=0) (a:=up H) hr hr' ?_ (by simp)).mono (ht i)
  rw [he i]
  exact hp.map (fun _ a => F i a j)

end
end Erdos137.Price
#print axioms Erdos137.Price.basal_upper
