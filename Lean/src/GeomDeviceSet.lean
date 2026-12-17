import GeomDeviceArm

/- Complete the marked family on the actual sum of all labels.
   Only the output correction may depend on the zoom. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock MvPolynomial Hermite NumberField
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  {G : Joint.Plan E A} [Fintype D] [DecidableEq D] {P : Mux E A Unit D 1}
  {g : Factor} {n b : ℕ} {κ C M T u ε δ : ℝ} {hk : 0 < κ} {U : Joint.Common E}
  [Fintype X] {v : InfinitePlace E} {d : Tuning G P g hk U C n M T u ε}

abbrev DeviceSet (d : Tuning G P g hk U C n M T u ε) := ∀ v m, MarkedDevice (d v m)

structure Adjustment (d : Tuning G P g hk U C n M T u ε) (v : InfinitePlace E) (b : ℕ) where
  r : ∀ m : Mark G, Selected (pin G D m) n →
    MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E)
  safe : ∀ m p, High (load G P g hk C v n T u b) (M/b) (r m p)

namespace Adjustment
variable (r : Adjustment d v b) (B : DeviceSet d)

def family (p : Paths G D n) (h : ¬ ordinaryPath G p) :
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p := by
  rcases p with ⟨i,x⟩
  rcases i with i|⟨j,l,k⟩
  · exact False.elim (h ⟨⟨i,x⟩,rfl⟩)
  let m : Mark G := ⟨j,l⟩
  let p : Selected (pin G D m) n := ⟨⟨pin G D m k,x⟩,k,rfl⟩
  exact (B v m).arm p (r.r m p) (r.safe m p)

theorem at_mark (m : Mark G) (p : Selected (pin G D m) n) :
    r.family B p.val (nonordinary G m p) = (B v m).arm p (r.r m p) (r.safe m p) := by
  rcases p with ⟨⟨i,x⟩,k,hk⟩
  change pin G D m k = i at hk
  subst i
  rfl

end Adjustment

structure Finish (B : DeviceSet d) (h : Prepared G P g hk C v n T u M)
    (b : ℕ) (δ : ℝ) where
  shift : Adjustment d v b
  link : (routing G P g n).Coupling (combine h (shift.family B))
  bound : Local link δ

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Adjustment.at_mark
