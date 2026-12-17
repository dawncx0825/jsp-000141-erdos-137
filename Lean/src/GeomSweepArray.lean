import GeomSweepCharge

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
variable {M T C u ε δ : ℝ} (U : Joint.Common E)

section
variable {G P g hk U}
    (d : Tuning G P g hk U C n M T u ε)
    (hM : 0 < M) (hu : 0 < u)
    (hg : ∀ v, Good G P g hk C v n M δ)
    (hp : ∀ v, Prepared G P g hk C v n T u M)
    (B : FullSet d) (finish : ∀ b v, FullFinish B (hp v) b δ)

def makeArray (hM : 0 < M) (hu : 0 < u) (hg : ∀ v, Good G P g hk C v n M δ)
    (hp : ∀ v, Prepared G P g hk C v n T u M)
    (B : FullSet d) (finish : ∀ b v, FullFinish B (hp v) b δ) :
    ArrayData G P g hk C n M T u δ where
  positive := hM
  small := hu
  good := hg
  ready := hp
  n₀ := 1
  size := by decide
  arm b _ v := (finish b v).shift.fullFamily B
  anchor b _ v m p := by
    rw [(finish b v).shift.full_at_mark B m p]
    rfl
  link b _ v := (finish b v).link
  bound b _ v := (finish b v).bound

omit [Nonempty X] in
theorem full_lifts :
    ExtendedDevices G P g hk U d (makeArray d hM hu hg hp B finish) := by
  intro v m
  refine ⟨(B v m).B,(B v m).Y,(B v m).echo_valid,(B v m).valid,?_⟩
  intro b hb p x
  rw [ArrayData.quotient,dite_eq_left hb]
  change ((finish b v).shift.fullFamily B p.val (nonordinary G m p)).z x = _
  rw [Adjustment.full_at_mark]
  rfl

end

def ScalarReady (n : ℕ) (C M δ : ℝ) :=
  ∃ B : ℝ, ∀ (T u : ℝ),
      (∀ m, Ordered G P g m C (rad G P g hk C v n) κ M T) →
      ∀ b : ℕ, ∃ Q : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E),
        High (load G P g hk C v n T u b) (M/b) Q ∧
        ∀ (τ : AlgebraicClosure E →+* ℂ), τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
        ∀ z : (routing G P g n).Vars b → ℂ, ∀ hz : OnTorus G P g C z κ M (rad G P g hk C v n),
          let a := angles G P g hk v n C b z hz
          let r := (compensation G P g hk v n τ b a).re + δ/2
          0 ≤ r+B ∧ ‖eval₂Hom τ z (1 + warp Q)‖ ≤ Real.exp r

theorem scalar_ready (n : ℕ) (C : ℝ) [IsTotallyComplex E] {r : E}
    (hr : r^2 = 3) (hδ : 0 < δ) : ∀ᶠ M in atTop, ScalarReady G P g hk v n C M δ := by
  obtain ⟨B,hB⟩ := actual_scalar G P g hk v n C hr (half_pos hδ)
  exact hB.mono fun _ h => ⟨B,h⟩

theorem finish_ready (d : Tuning G P g hk U C n M T u ε)
    (hd : ∀ v m, M ≤ T^2*(d v m).r) (L : Rack G P g n)
    (h : Prepared G P g hk C v n T u M) (s : ScalarReady G P g hk v n C M δ)
    {η : ℝ} (hc : ∀ m, (L v m).Certified hk v M η)
    (hδ : (∑ _ : Mark G, η/2) + δ/2 ≤ δ) (b : ℕ) :
    Nonempty (FullFinish (L.fullSet d) h b δ) := by
  obtain ⟨B,hB⟩ := s
  obtain ⟨Q,hQ,hq⟩ := hB T u (fun m => (d v m).order) b
  exact ⟨⟨L.adjust d b v hd,L.couple d b v hd h Q hQ,L.payment d hd b v h Q hQ hc hδ B hq⟩⟩


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.full_lifts
#print axioms Erdos137.Relative.Multiplex.Gather.finish_ready
