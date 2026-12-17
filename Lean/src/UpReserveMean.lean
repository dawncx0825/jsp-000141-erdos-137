import UpReserveBudget
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical BigOperators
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

variable {L a : ℕ} [NeZero L] {D τ : ℝ}
theorem prefix_mean (U : Finset (FinPlace E)) (ha : a ≤ L)
    (δ : ℕ → ℝ) (hδ : ∀ i < L+a, |δ i| ≤ D)
    (f : Fin L → ℝ) (h : ∀ i, f i ≤
      (∑ v ∈ U, v.place.weight) * δ i - (∑ v ∈ U, v.place.weight) * δ (i.val+a) + τ) :
    (𝔼 i, f i) ≤ 2 * a * ((∑ v ∈ U, v.place.weight) * D) / L + τ := by
  refine slide_avg ha (fun i => (∑ v ∈ U, v.place.weight) * δ i) ?_ f h
  intro i hi
  have hu : 0 ≤ ∑ v ∈ U, v.place.weight := sum_nonneg fun v _ => v.place.weight_pos.le
  rw [abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left (hδ i hi) hu

theorem prefix_chain (U : Finset (FinPlace E)) (ha : a ≤ L) (hk : 0 < κ) (hr : 0 < scale)
    (δ : ℕ → ℝ) (hδ : ∀ i < L+a, |δ i| ≤ D)
    (B : Fin L → Env Z) (T : ∀ i, Test E (B i)) (ht : ∀ i, (T i).Pure)
    (c : Fin L → J → Cut) (z : Fin L → J → Z → β → 𝓞 E)
    (hz : ∀ i j, (B i).Typed (c i j).I (z i j)) (d : Fin L → J → ℝ)
    (m : ℕ → ℕ)
    (hb : ∀ i, (W.C.cost (T i) + allotment (c i) (d i) β E H (m i) (m (i.val+a)) -
      W.C.cost (advance (T i) (hz i) H (m (i.val+a)))) / scale ≤ δ i - δ (i.val+a))
    (hf : ∀ i, κ * (T i).fee ≤ τ * scale) :
    (𝔼 i, ∑ v ∈ U, v.place.weight * prefixGap W v κ scale (T i) (hz i) (d i) H
       (m i) (m (i.val+a))) ≤ 2 * a * ((∑ v ∈ U, v.place.weight) * D) / L + τ :=
  prefix_mean U ha δ hδ _ fun i =>
    prefix_step W (T i) (hz i) (d i) H (m i) (m (i.val+a)) hk hr (ht i) U (hb i) (hf i)

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_chain

