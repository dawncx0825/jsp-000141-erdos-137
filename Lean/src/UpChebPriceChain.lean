import UpChebPriceVarying
import UpReserveMean
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile Erdos137.Taps.Panel
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

structure ReserveSteps (W : WindowPrice.System E) (k : ℕ) (U : Finset (FinPlace E))
    (κ scale ξ : ℝ) (m : ℕ → ℕ) where
  a : ℕ
  ha : a ≤ k+1
  δ : ℕ → ℝ
  D : ℝ
  τ : ℝ
  H : ℝ
  hδ : ∀ i < k+1+a, |δ i| ≤ D
  Z : Type
  [fin : Finite Z]
  [ne : Nonempty Z]
  J : Type
  β : Type
  [finJ : Fintype J]
  [finβ : Fintype β]
  B : Fin (k+1) → Env Z
  T : ∀ i, Test E (B i)
  ht : ∀ i, (T i).Pure
  c : Fin (k+1) → J → Cut
  z : Fin (k+1) → J → Z → β → 𝓞 E
  hz : ∀ i j, (B i).Typed (c i j).I (z i j)
  d : Fin (k+1) → J → ℝ
  hb : ∀ i, (W.C.cost (T i) + allotment (c i) (d i) β E H (m i) (m (i.val+a)) -
    W.C.cost (advance (T i) (hz i) H (m (i.val+a)))) / scale ≤ δ i - δ (i.val+a)
  hf : ∀ i, κ * (T i).fee ≤ τ * scale
  he : 2 * a * ((∑ v ∈ U, v.place.weight) * D) / ((k+1:ℕ):ℝ) + τ ≤ ξ

attribute [instance] ReserveSteps.fin ReserveSteps.ne ReserveSteps.finJ ReserveSteps.finβ

variable {W : WindowPrice.System E} {U : Finset (FinPlace E)} {κ scale ξ : ℝ}
    {m : ℕ → ℕ} (p : ReserveSteps W k U κ scale ξ m)

def ReserveSteps.gap (i : Fin (k+1)) (v : FinPlace E) :=
  prefixGap W v κ scale (p.T i) (p.hz i) (p.d i) p.H (m i) (m (i.val+p.a))

theorem ReserveSteps.bound (hk : 0 < κ) (hr : 0 < scale) :
    (𝔼 i, ∑ v ∈ U, v.place.weight * p.gap i v) ≤ ξ :=
  (prefix_chain W p.H U p.ha hk hr p.δ p.hδ p.B p.T p.ht p.c p.z p.hz p.d m p.hb p.hf).trans p.he

end
end Erdos137.Price
#print axioms Erdos137.Price.ReserveSteps.bound
