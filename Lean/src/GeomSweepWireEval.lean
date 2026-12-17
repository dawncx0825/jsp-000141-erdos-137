import GeomSweepWire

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

variable (z : (routing G P g n).Vars b → ℂ)
  (τ : AlgebraicClosure E →+* ℂ) (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)

omit [Fintype X] [NumberField E] in
theorem eval_drop {I : Type} (x : I → ℂ) (Q : MvPolynomial (Option I) E) :
    eval₂Hom v.embedding x (dropZero Q) = eval₂Hom v.embedding (blankSlot x) Q := by
  rw [dropZero,eval₂Hom_bind₁]
  congr 2
  funext i
  cases i <;> simp [blankSlot]

include he in
omit [Fintype X] in
theorem eval_push (Q : MvPolynomial (Act G m D n) E) :
    eval₂Hom τ (z ∘ some) (pushPoly G P g m b Q) =
    eval₂Hom v.embedding (point G P g m z ∘ some) Q := by
  rw [pushPoly,eval₂Hom_rename,eval₂Hom_map_hom,he]
  rfl

namespace Circuit
variable {G P g m} (L : Circuit G P g m n) (C : ℝ)
  (p j : Selected (pin G D m) n) (x : ((G.mux P).grid g n).Assign b)

include he in
omit [Fintype X] in
theorem eval_links :
    (Real.exp (-2*C):ℂ) * eval₂Hom τ z (warp (L.links b p j)) =
      rotate (spinTop G P g m b C z) (L.priceZ v (point G P g m z)) p j := by
  rw [warp,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename,links,map_mul,map_mul,
    eval₂Hom_X',eval₂Hom_X',eval_push G P g m v b z τ he,eval₂Hom_map_hom]
  simp only [rotate,spinTop,priceZ,Pi.smul_apply,smul_eq_mul]
  rw [show -2*C = -C + -C by ring,Real.exp_add,Complex.ofReal_mul]
  change _ = _ * ((1-z none) * _) * _
  simp only [Function.comp_apply]
  ring

include he in
theorem eval_offset :
    eval₂Hom τ z (warp (L.offset b p)) =
      -(z (some (topPort G P g m b p)) * ((1-z none) *
        eval₂Hom v.embedding (blankSlot (point G P g m z ∘ some)) (L.predicted b p))) := by
  rw [warp,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename,offset,map_neg,map_mul,
    eval₂Hom_X',eval_push G P g m v b z τ he,eval_drop]
  simp only [Function.comp_apply]
  ring

include he in
theorem eval_arm :
    (Real.exp (-C):ℂ) * eval₂Hom τ z
      (MvPolynomial.X (some (topPort G P g m b p)) * extendedPoly G P g m L.B L.Y p b x +
        warp (L.offset b p)) =
      Hermite.phase (spinTop G P g m b C z) (L.priceW v (point G P g m z) τ b x) p := by
  rw [map_add,map_mul,eval₂Hom_X',extendedPoly,eval₂Hom_rename,L.eval_offset v b z τ he p]
  simp only [Hermite.phase,spinTop,priceW,show point G P g m z none = z none from rfl]
  unfold point
  ring

end Circuit

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Circuit.eval_links
#print axioms Erdos137.Relative.Multiplex.Gather.Circuit.eval_arm
