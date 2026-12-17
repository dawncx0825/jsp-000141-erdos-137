import GeomSweepDue

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
open Filter Topology

open MvPolynomial

namespace Rack
variable {G P g hk v} (L : Rack G P g n)
  {U : Joint.Common E} {M T C u ε : ℝ} (d : Tuning G P g hk U C n M T u ε)
  (hd : ∀ v m, M ≤ T^2*(d v m).r) (b : ℕ) (v : InfinitePlace E)
  (h : Prepared G P g hk C v n T u M)
  (Q₀ : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E))
  (hQ : High (load G P g hk C v n T u b) (M/b) Q₀)
  (z : (routing G P g n).Vars b → ℂ) (τ : AlgebraicClosure E →+* ℂ)
  (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
local notation "J₀" => L.couple d b v hd h Q₀ hQ

variable {δ η : ℝ} (hc : ∀ m, (L v m).Certified hk v M η)
  (hz : OnTorus G P g C z κ M (rad G P g hk C v n))
local notation "AA" => angles G P g hk v n C b z hz
local notation "ZZ" => cov G P g C (rig J₀) τ z
local notation "WW" => response G P g C (rig J₀) τ z
local notation "FF" => compensation G P g hk v n τ b AA

include he hc hz in
theorem summed_charge (hδ : (∑ _ : Mark G, η/2) + δ/2 ≤ δ) :
    ∃ hs : ∀ m, Strict (piece D ZZ m),
      (∑ m, payout (P := P) (g := g) (b := b) ZZ WW hs m) + ((FF).re + δ/2) ≤
        (∑ m, markerDue G P g hk v n m) + δ := by
  choose hs hh using fun m => L.charge m d hd b v h Q₀ hQ z τ he (hc m) hz
  refine ⟨hs,?_⟩
  have hsum := sum_le_sum (s := univ) fun m _ => hh m
  rw [sum_add_distrib,sum_add_distrib] at hsum
  rw [compensation,Complex.re_sum,← add_assoc]
  exact (add_le_add hsum (le_refl _)).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl hδ)

def payment (hc : ∀ m, (L v m).Certified hk v M η)
    (hδ : (∑ _ : Mark G, η/2) + δ/2 ≤ δ)
    (B : ℝ) (hb : ∀ (τ : AlgebraicClosure E →+* ℂ),
      τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      ∀ (z : (routing G P g n).Vars b → ℂ),
      ∀ hz : OnTorus G P g C z κ M (rad G P g hk C v n),
        let a := angles G P g hk v n C b z hz
        let r := (compensation G P g hk v n τ b a).re + δ/2
        0 ≤ r+B ∧ ‖eval₂Hom τ z (1 + warp Q₀)‖ ≤ Real.exp r) : Local J₀ δ where
  fixed _ _ := rfl
  diag := L.no_ordinary d hd b v h Q₀ hQ
  off := L.no_cross d hd b v h Q₀ hQ
  slack := B
  cost τ he z hz := by
    obtain ⟨hs,hs'⟩ := L.summed_charge d hd b v h Q₀ hQ z τ he hc hz hδ
    exact ⟨hs,_,(hb τ he z hz).2,(hb τ he z hz).1,hs'⟩

end Rack


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.summed_charge
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.payment
