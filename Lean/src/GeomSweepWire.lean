import GeomSweepCert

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
open Filter Topology

open MvPolynomial

variable (b : ℕ)
def topPort (p : Selected (pin G D m) n) : (routing G P g n).ports b :=
  .inl ⟨p.val,cursor G P g m p 0⟩

def spinTop (C : ℝ) (z : (routing G P g n).Vars b → ℂ) : Vec (Selected (pin G D m) n) :=
  fun p => (Real.exp (-C) : ℂ) * z (some (topPort G P g m b p))

def pushPoly (Q : MvPolynomial (Act G m D n) E) :=
  rename (port G P g m n b) (MvPolynomial.map (algebraMap E (AlgebraicClosure E)) Q)

def dropZero {I : Type} (Q : MvPolynomial (Option I) E) :=
  bind₁ (fun i => i.elim 0 (fun a => MvPolynomial.X a)) Q

namespace Circuit
variable {G P g m} (L : Circuit G P g m n)
  (p j : Selected (pin G D m) n)

def offset : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E) :=
  -(MvPolynomial.X (topPort G P g m b p) *
    pushPoly G P g m b (dropZero (L.predicted b p)))

def links : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E) :=
  MvPolynomial.X (topPort G P g m b p) * MvPolynomial.X (topPort G P g m b j) *
    pushPoly G P g m b (MvPolynomial.map (algebraMap (𝓞 E) E) (L.C p j))

omit [Fintype X] in
theorem link_sym : L.links b p j = L.links b j p := by
  rw [links,links,L.sym p j,mul_comm (MvPolynomial.X (topPort G P g m b p))]

variable {C M T u ε : ℝ} {U : Joint.Common E} {hk v}
  (d : Dial G P g hk U C n M T u ε v m) (hd : M ≤ T^2*d.r)

include d in
theorem high_push (Q : MvPolynomial (Act G m D n) E) :
    High (load G P g hk C v n T u b) 0 (pushPoly G P g m b Q) := by
  let w := wt G P g m C (rad G P g hk C v n) κ T
  have hw (i : Act G m D n) : 0 ≤ w i := by
    let q := beginAt (pin G D m) i.1 + i.2.val
    let p : Live (pin G D m) n q := ⟨i,rfl⟩
    exact d.positive.le.trans ((Node.allow M d.positive.le).trans ((d.order q).large p))
  have h := ((High.generic hw Q).embed (algebraMap E (AlgebraicClosure E))).scale
    (z := load G P g hk C v n T u b) (port G P g m n b) (Nat.cast_nonneg b) (fun _ => rfl)
  rw [zero_div] at h
  exact h

include d hd in
theorem high_top :
    High (load G P g hk C v n T u b) (M/b)
      (MvPolynomial.X (topPort G P g m b p) : MvPolynomial _ (AlgebraicClosure E)) :=
  (High.var _).weaken (div_le_div_of_nonneg_right (MarkedDevice.head_score p d hd) (Nat.cast_nonneg _))

include d hd in
theorem high_offset :
    High (load G P g hk C v n T u b) (M/b) (L.offset b p) := by
  let := Fintype.ofFinite ((routing G P g n).ports b)
  exact ((high_top b p d hd).mul (high_push b d _)).neg.weaken (by rw [add_zero])

include d hd in
theorem high_links :
    High (load G P g hk C v n T u b) (M/b) (L.links b p j) := by
  let := Fintype.ofFinite ((routing G P g n).ports b)
  refine (((high_top b p d hd).mul (high_top b j d hd)).mul (high_push b d _)).weaken ?_
  rw [add_zero]
  exact le_add_of_nonneg_right (div_nonneg d.positive.le (Nat.cast_nonneg _))

end Circuit

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Circuit.high_offset
#print axioms Erdos137.Relative.Multiplex.Gather.Circuit.high_links
