import GeomDeviceSlot

/- The reset identity is for the very same polynomial and assignment
   that are used by the valuation and Hermite estimates. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock MvPolynomial Newton Hermite
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) (p : Selected (pin G D m) n)
  (B : Device E (pin G D m) n) {v : FinPlace E} {M : ℝ} {w : Act G m D n → ℝ}
  {hw : ∀ q, Layer.Order.Weights (ν (pin G D m) (G.mux P) g) w
    (fun p : Live (pin G D m) n q => p.val) M}

set_option maxHeartbeats 1200000 in
theorem device_seed (T : ℝ) (b : ℕ) (x : ((G.mux P).grid g n).Assign b)
    (hs : B.Safe) (hv : B.Valid (G.mux P) g v w M hw) :
    MvPolynomial.X (.inl ⟨p.val,cursor G P g m p 0⟩) * specialize (poly G P g m B p b x) =
      ((routing G P g n).experiment (algebraMap E (AlgebraicClosure E)) T b).poly p.val x := by
  rw [← Routing.ordinary_seed,poly,specialize_rename,B.seed _ _ _ _ hs hv]
  simp only [Routing.ordinary,map_sum,map_prod,map_mul,rename_X,rename_C,Routing.coord,
    specialize,eval₂Hom_X',eval₂Hom_C,Newton.coord,Option.elim_some,Finset.mul_sum]
  unfold Mux.Term
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have h (a : Option (((G.mux P).grid g n).Piece p.val)) := spine G P g m p b (j,a)
  simp_rw [h]
  rw [← Finset.mul_sum,← map_sum,← mul_assoc]
  exact congrArg (_ * ·) (congrArg MvPolynomial.C (datum_eq G P g m p b x j).symm)

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.device_seed
