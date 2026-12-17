import PriceWarmGap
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

def advance := T + ∑ j, stamp (hz j) H m

def allotment (c : J → Cut) (d₀ : J → ℝ) (β : Type) [Fintype β] (E : Type)
    [Field E] [NumberField E] (H : ℝ) (s m : ℕ) :=
  ∑ u, (c u).J.mass * ((H-d₀ u) *
    (Nat.card β * (Module.finrank ℚ E * (log m - log s))))

omit [Finite Z] [Nonempty Z] [NumberField E] in
theorem advance_pure (ht : T.Pure) : (advance T hz H m).Pure := by
  unfold advance stamp
  refine (Test.all_add ..).mpr ⟨ht,?_⟩
  refine sum_induction _ (fun t : Test E B => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  intro j _
  refine sum_induction _ (fun t : Test E B => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  simp [Test.Pure,Test.tap]

theorem advance_fee : (advance T hz H m).fee = T.fee := by
  simp only [advance,stamp,map_add,map_sum]
  simp [Test.tap, Test.fee,Test.run]

theorem prefix_upper (hk : 0 < κ) (hr : 0 < scale) (ht : T.Pure) :
    prefixGap W v κ scale T hz d₀ H s m ≤
      (W.C.cost T + allotment c d₀ β E H s m - W.C.cost (advance T hz H m)) / scale +
      κ * (T.fee / v.place.weight) / scale := by
  have h := W.pf_single v hk (advance_pure T hz H m ht)
  rw [advance_fee] at h
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hr.le
  unfold allotment
  unfold advance at *
  linarith only [h]

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_upper

