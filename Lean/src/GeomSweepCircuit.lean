import GeomSweepUniform
import UpStrictCov
import UpStrictHead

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

def blankSlot {I : Type} (a : I → ℂ) := fun i : Option I => i.elim (0:ℂ) a

structure Circuit (n : ℕ) where
  B : Device E (pin G D m) n
  Y : Echo E (pin G D m) n
  C : Selected (pin G D m) n → Selected (pin G D m) n → MvPolynomial (Act G m D n) (𝓞 E)
  sym : ∀ i j, C i j = C j i
  safe : B.Safe
  echo_safe : Y.Safe
  valid : ∀ p w M (h : SheetOrder (pin G D m) (G.mux P) g (n := n) w M),
    B.Valid (G.mux P) g p w M h
  echo_valid : ∀ p w M, SheetOrder (pin G D m) (G.mux P) g (n := n) w M → Y.Valid p w M

namespace Circuit
variable {G P g m} (L : Circuit G P g m n)
  (a : disk G P g m hk v n) (z : Option (Act G m D n) → ℂ)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (x : ((G.mux P).grid g n).Assign b)

def predicted (b : ℕ) (i : Selected (pin G D m) n) :=
  L.Y.originFinal L.B (fun _ => origin G m b) i

def priceZ (z : Option (Act G m D n) → ℂ) : Mat (Selected (pin G D m) n) :=
  (1-z none) • fun i j => eval₂Hom (v.embedding.comp (algebraMap (𝓞 E) E)) (z ∘ some) (L.C i j)

def priceW : Vec (Selected (pin G D m) n) :=
  fun i => eval₂Hom τ z (L.Y.final L.B (G.mux P) g (algebraMap E (AlgebraicClosure E)) x i) -
    (1-z none) * eval₂Hom v.embedding (blankSlot (z ∘ some)) (L.predicted b i)

def Certified (M δ : ℝ) : Prop :=
  ∀ (a : disk G P g m hk v n) (z : Option (Act G m D n) → ℂ),
    z ∘ some = a.val → ‖z none‖ ≤ Real.exp (-M/κ) →
    ∀ (τ : AlgebraicClosure E →+* ℂ), τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
    ∀ (b : ℕ) (x : ((G.mux P).grid g n).Assign b),
    ∃ h : Strict (L.priceZ v z), Q (L.priceZ v z) h (L.priceW v z τ b x) ≤
      (state G P g m hk v τ b x a 0).value + δ

variable {C M T u ε : ℝ} {U : Joint.Common E}

def device (d : Dial G P g hk U C n M T u ε v m) : FullDevice d where
  B := L.B
  safe := L.safe
  valid := L.valid _ _ _ d.order
  Y := L.Y
  echo_safe := L.echo_safe
  echo_valid := L.echo_valid _ _ _ d.order

end Circuit

namespace Attempt
variable {G P g m hk v} (Y : Attempt G P g m hk v n)

private theorem q_change {I : Type} [Fintype I] {Z Z' : Mat I} (h : Z = Z')
    (hz : Strict Z) (hz' : Strict Z') (x : Vec I) : Q Z hz x = Q Z' hz' x := by
  subst Z'
  rfl

theorem energy {δ : ℝ} (h : Y.closeQ δ) :
    ∃ hz : Strict Y.resultZ, Q Y.resultZ hz Y.result ≤
      (state G P g m hk v Y.tests.2.1.val Y.tests.1 Y.tests.2.2 Y.a 0).value + δ := by
  obtain ⟨hz,hq⟩ := h
  rw [Y.ideal_eq] at hq
  refine ⟨hz,hq.trans_eq (congrArg (· + δ) ?_)⟩
  exact q_change (fixed_eq G P g m hk v Y.tests.2.1.val Y.tests.1 Y.tests.2.2 Y.a 0).symm _ _ _

end Attempt

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Attempt.energy
#print axioms Erdos137.Relative.Multiplex.Gather.Circuit.device
