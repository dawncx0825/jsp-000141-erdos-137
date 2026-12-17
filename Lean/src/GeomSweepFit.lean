import GeomSweepStep

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (a : disk G P g m hk v n)
open MvPolynomial Filter

variable (Z : ℕ → CovData G (D := D) m n) (d : ℕ) {ε : ℝ}
  (B : ∀ q, Recipe.Painted (cfg G P g m hk v Z d q) v.embedding (panel G P g m hk v n) ε)
  (f : E →+* E)

set_option maxHeartbeats 540000 in
theorem tape_fits :
    ∀ᶠ M in atTop, ∀ (a : disk G P g m hk v n) (z : Option (Act G m D n) → ℂ),
      z ∘ some = a.val → ‖z none‖ ≤ Real.exp (-M/κ) →
      ∀ R : Tape (pin G D m) n, R.Follows (Recipe.device B f) (Recipe.echo B) v.embedding z →
      Fits G P g m hk v a R (projectZ G P g m hk v a Z) d ε := by
  filter_upwards [Recipe.close_all B f hk] with M h
  intro a z hz hδ R hR
  have hr : ∀ i, ‖z (some i)‖ ≤ panel G P g m hk v n i := by
    intro i
    rw [show z (some i) = a.val i from congrFun hz i]
    exact a.property i
  have hs (J : Node.Pol (Act G m D n)) (Q : Ink (pin G D m) n E)
      (hp : Recipe.Sharp v.embedding (panel G P g m hk v n) ε M κ J Q) :
      ‖eval₂Hom v.embedding z Q - eval a.val J‖ < ε := by
    rw [← hz]
    exact hp z hr hδ
  constructor
  · intro q i
    obtain ⟨hw,ha,_⟩ := h q (Device.early i)
    have he := step_act G P g m hk v a R Z d q i
    dsimp only at he
    rw [hR.step q i,← he,add_assoc,add_assoc (R.src q i),add_sub_add_left_eq_sub]
    exact Tape.estimate (fun j => hs _ _ (ha i j)) (fun k => hs _ _ (hw i k))
      (R.digits q) (R.next q)
  intro q p hp
  have hq : q < last (D ⊕ G.Col) n + 2 := by have := final_time (pin G D m) p; omega
  obtain ⟨_,_,hw,ha⟩ := h q hq
  have he := step_idle G P g m hk v a R Z d q p
  dsimp only at he
  rw [hR.echo,← he]
  exact Tape.estimate (fun j => hs _ _ (ha p j)) (fun k => hs _ _ (hw p k))
    (R.digits q) (R.next q)


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.tape_fits
