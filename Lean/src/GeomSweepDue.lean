import GeomSweepRig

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

variable {δ : ℝ} (hc : (L v m).Certified hk v M δ)
  (hz : OnTorus G P g C z κ M (rad G P g hk C v n))
local notation "A₀" => angles G P g hk v n C b z hz m
local notation "Z₀" => piece D (cov G P g C (rig J₀) τ z) m
local notation "W₀" => response G P g C (rig J₀) τ z

include hc he hz in
theorem pointwise_charge :
    ∃ hs : Strict Z₀, ∀ x, Q Z₀ hs
      (Hermite.restrict (partition G D n) (W₀ x) (.inr m)) ≤
      (state G P g m hk v τ b x A₀ 0).value + δ := by
  have ha := hc A₀ (point G P g m z) rfl (warp_norm G P g m hk v z hz).le τ he b
  have ht : ∀ p, ‖spinTop G P g m b C z p‖ = 1 := top_norm G P g m hk v z hz
  rw [L.reading_z m d hd b v h Q₀ hQ z τ he]
  obtain ⟨hp,_⟩ := ha Classical.ofNonempty
  refine ⟨rotate_strict _ (fun i => (ht i).le) hp,?_⟩
  intro x
  rw [L.reading_w m d hd b v h Q₀ hQ z τ he x]
  exact (rotate_Q _ ht hp ((L v m).priceW v (point G P g m z) τ b x)).le.trans (ha x).choose_spec

include hc he hz in
theorem charge :
    ∃ hs : Strict Z₀, (𝔼 x, Q Z₀ hs
      (Hermite.restrict (partition G D n) (W₀ x) (.inr m))) / 2 +
      (scalar G P g m hk v τ b A₀).re ≤ markerDue G P g hk v n m + δ/2 := by
  obtain ⟨hs,hs'⟩ := L.pointwise_charge m d hd b v h Q₀ hQ z τ he hc hz
  have hsum := expect_le_expect (s := univ) fun x _ => hs' x
  rw [expect_add_distrib,Fintype.expect_const] at hsum
  simp only [state_zero] at hsum
  have hu := tour_unit G P g m hk v τ b A₀ (angle_norm G P g hk v n C b z hz m)
  rw [Chain.average _ _ hu] at hsum
  refine ⟨hs,?_⟩
  have hbill := tour_price G P g m hk v τ b A₀ he
  simp only [scalar,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.one_re,
    Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im,neg_zero,zero_div,zero_mul,sub_zero]
  linarith only [hsum,hbill]

end Rack


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.pointwise_charge
#print axioms Erdos137.Relative.Multiplex.Gather.Rack.charge
