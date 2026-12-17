import GeomSweepCircuit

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

set_option maxHeartbeats 700000 in
theorem certify (L : Circuit G P g m n) {M δ : ℝ}
    (d : ℕ) (e : ℝ) (Z : ℕ → CovData G (D := D) m n)
    (hQ : ∀ Y : Attempt G P g m hk v n, Y.d = d → Y.e = e → Y.closeQ δ)
    (hδ : Real.exp (-M/κ) ≤ e)
    (hZ : ∀ a : disk G P g m hk v n, ∀ q i j,
      ‖projectZ G P g m hk v a Z q i j - fixedZ G P g m hk v a q i j‖ ≤ e)
    (hC : ∀ a : disk G P g m hk v n, ∀ i j,
      ‖eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) a.val (L.C i j) -
        (fixed G P g m hk v a 0).Z i j‖ < e)
    (hf : ∀ u, v.embedding (L.B.conj u) = star (v.embedding u))
    (hF : ∀ (a : disk G P g m hk v n) (z : Option (Act G m D n) → ℂ),
      z ∘ some = a.val → ‖z none‖ ≤ Real.exp (-M/κ) →
      ∀ R : Tape (pin G D m) n, R.Follows L.B L.Y v.embedding z →
      Fits G P g m hk v a R (projectZ G P g m hk v a Z) d e) :
    L.Certified hk v M δ := by
  intro a z hz hsmall τ hτ b x
  let μ (q : ℕ) : Edge G (D := D) m n q → E := origin G m b
  have hμ (q) (i : Edge G (D := D) m n q) (hi : i.val.2.val = 0) : μ q i = 0 :=
    ite_eq_left hi
  let z₀ := blankSlot (z ∘ some)
  have hz₀ : z₀ ∘ some = a.val := hz
  have hsmall₀ : ‖z₀ none‖ ≤ Real.exp (-M/κ) := by
    change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]
    exact (Real.exp_pos _).le
  let R := Tape.raw L.B L.Y z (G.mux P) g (algebraMap E (AlgebraicClosure E)) τ x
  let S := Tape.center L.B L.Y v.embedding z₀ μ hμ
  let W : Attempt G P g m hk v n :=
    { tests := ⟨b,⟨τ,hτ⟩,x⟩
      a := a
      d := d
      e := e
      z := z none
      small := hsmall.trans hδ
      Z := projectZ G P g m hk v a Z
      close := hZ a
      outZ := fun i j => eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) (z ∘ some) (L.C i j)
      endClose := fun i j => by rw [hz]; exact (hC a i j).le
      raw := R
      center := S
      hraw := hF a z hz hsmall R (Tape.raw_follows _ _ _ _ _ _ _ _ _ hτ hf)
      hcenter := hF a z₀ hz₀ hsmall₀ S (Tape.center_follows _ _ _ _ _ _ hf)
      raw_src := fun _ => rfl
      center_src := fun _ _ => rfl
      raw_end := L.B.end_observed (G.mux P) g (algebraMap E (AlgebraicClosure E)) τ x z
      center_end := fun p => by
        change eval₂Hom v.embedding z₀ (L.B.originNode μ p (n+2)) = 0
        rw [Device.origin_tail,map_zero] }
  have hw : W.result = L.priceW v z τ b x := by
    funext i
    change R.output i - (1-z none) * S.output i = _
    rw [show R.output i = _ from Tape.raw_output L.B L.Y z (G.mux P) g
      (algebraMap E (AlgebraicClosure E)) τ x i,
      show S.output i = _ from Tape.center_output L.B L.Y v.embedding z₀ μ hμ i]
    rfl
  obtain ⟨h,h'⟩ := W.energy (hQ W rfl rfl)
  rw [hw] at h'
  exact ⟨h,h'⟩
theorem actual_circuit (R : Type) [Field R] [NumberField R] [IsTotallyReal R]
    [Algebra R E] [IsGalois R E] [IsTotallyComplex E] {r : E} (hr : r^2 = 3)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : Circuit G P g m n, ∀ᶠ M in atTop, L.Certified hk v M δ := by
  obtain ⟨d,e,he,hQ⟩ := uniform_q G P g m hk v n hδ
  obtain ⟨Z,hZ⟩ := cov_polys G P g m hk v n he
  obtain ⟨C,hC,hC'⟩ := cov_approx G P g m hk v n hr he
  let f := conjugator R v.embedding
  let B (q) := Recipe.build (cfg G P g m hk v Z d q) (global_dense hr v.embedding)
    (r := panel G P g m hk v n) (fun _ => (Real.exp_pos _).le) he
  let L : Circuit G P g m n :=
    { B := Recipe.device B f
      Y := Recipe.echo B
      C := C
      sym := hC
      safe := Recipe.device_safe B f
      echo_safe := Recipe.echo_safe B
      valid := fun p _ _ h => Recipe.reusable B f p h
      echo_valid := fun p _ _ h => Recipe.echo_reusable B p h }
  refine ⟨L,?_⟩
  have ht : Tendsto (fun M : ℝ => -M/κ) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hk)
  filter_upwards [tape_fits G P g m hk v Z d B f,
    (Real.tendsto_exp_atBot.comp ht).eventually (gt_mem_nhds he)] with M h hM
  exact certify G P g m hk v L d e Z hQ (le_of_lt hM) hZ hC' (conjugator_eq R v.embedding) h


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.certify
#print axioms Erdos137.Relative.Multiplex.Gather.actual_circuit
