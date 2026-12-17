import GeomDeviceSeed

/- A marked arm in the common routing. The offset remains free for
   restoring the centers at the final output. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock MvPolynomial Hermite NumberField
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  {G : Joint.Plan E A} [Fintype D] [DecidableEq D] {P : Mux E A Unit D 1}
  {g : Factor} {n b : ℕ} {m : Mark G}
  {κ C M T u ε : ℝ} {hk : 0 < κ} {U : Joint.Common E}
  [Fintype X] {v : InfinitePlace E} (d : Dial G P g hk U C n M T u ε v m)

structure MarkedDevice (d : Dial G P g hk U C n M T u ε v m) where
  B : Device E (pin G D m) n
  safe : B.Safe
  valid : B.Valid (G.mux P) g U.P.v₀ (wt G P g m C (rad G P g hk C v n) κ T) M d.order

namespace MarkedDevice
variable {d} (Y : MarkedDevice d) (p : Selected (pin G D m) n)

theorem start_score (d : Dial G P g hk U C n M T u ε v m) :
    0 ≤ score G P g m C (rad G P g hk C v n) κ T p 0 := by
  rw [score_eq G P g U m C _ d.positive.le d.ready,Fin.val_zero]
  let H := (setup G P g U d.positive.le m (rad G P g hk C v n) κ C).build d.ready
  exact (mul_nonneg (sq_nonneg T) d.base.le).trans
    (((H.b p).fit (H.late p)).head (H.start p) (H.base p))

theorem poly_high (x : ((G.mux P).grid g n).Assign b) :
    High (shiftWeight (load G P g hk C v n T u b) (M/b)) 0
      (MvPolynomial.X ((routing G P g n).coord b p.val (cursor G P g m p 0)) *
        poly G P g m Y.B p b x) := by
  have ht := Y.B.node_high (G.mux P) g (algebraMap E (AlgebraicClosure E)) x
    d.positive Y.valid p 0
  have h := ht.scale (Option.map (port G P g m n b)) (Nat.cast_nonneg b)
    (weight_at G P g m C (rad G P g hk C v n) κ T u M b)
  rw [zero_div] at h
  let := Fintype.ofFinite (Option ((routing G P g n).ports b))
  exact ((High.var _).mul h).weaken (by
    rw [add_zero]
    exact div_nonneg (start_score p d) (Nat.cast_nonneg b))

def arm (r : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E))
    (hr : High (load G P g hk C v n T u b) (M/b) r) :
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p.val where
  start := cursor G P g m p 0
  z := poly G P g m Y.B p b
  seed x := device_seed G P g m p Y.B T b x Y.safe Y.valid
  high := Y.poly_high p
  integral x := integral_rename (Y.B.node_int (G.mux P) g
    (algebraMap E (AlgebraicClosure E)) x Y.safe p 0) _
  offset := r
  safe := hr

end MarkedDevice
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.MarkedDevice.arm
