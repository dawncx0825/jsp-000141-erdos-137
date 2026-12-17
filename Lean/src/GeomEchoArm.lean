import GeomEchoRun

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


structure FullDevice (d : Dial G P g hk U C n M T u ε v m) extends MarkedDevice d where
  Y : Echo E (pin G D m) n
  echo_safe : Y.Safe
  echo_valid : Y.Valid U.P.v₀ (wt G P g m C (rad G P g hk C v n) κ T) M

namespace FullDevice
variable {d} (Y : FullDevice d) (p : Selected (pin G D m) n)

theorem poly_high (x : ((G.mux P).grid g n).Assign b) :
    High (shiftWeight (load G P g hk C v n T u b) (M/b)) 0
      (MvPolynomial.X ((routing G P g n).coord b p.val (cursor G P g m p 0)) *
        extendedPoly G P g m Y.B Y.Y p b x) := by
  have ht := Y.Y.final_high Y.B (G.mux P) g (algebraMap E (AlgebraicClosure E)) x
    d.positive Y.echo_valid Y.valid p
  have h := ht.scale (Option.map (port G P g m n b)) (Nat.cast_nonneg b)
    (weight_at G P g m C (rad G P g hk C v n) κ T u M b)
  rw [zero_div] at h
  let := Fintype.ofFinite (Option ((routing G P g n).ports b))
  exact ((High.var _).mul h).weaken (by
    rw [add_zero]
    exact div_nonneg (MarkedDevice.start_score p d) (Nat.cast_nonneg b))

def arm (r : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E))
    (hr : High (load G P g hk C v n T u b) (M/b) r) :
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p.val where
  start := cursor G P g m p 0
  z := extendedPoly G P g m Y.B Y.Y p b
  seed x := by
    rw [extendedPoly,Newton.specialize_rename,Y.Y.reset _ _ _ _ _ Y.echo_safe]
    have he := device_seed G P g m p Y.B T b x Y.safe Y.valid
    rw [poly,Newton.specialize_rename] at he
    exact he
  high := Y.poly_high p
  integral x := integral_rename (Y.Y.final_int Y.B (G.mux P) g
    (algebraMap E (AlgebraicClosure E)) x Y.echo_safe Y.safe p) _
  offset := r
  safe := hr

end FullDevice

section
variable {δ : ℝ} {f : Tuning G P g hk U C n M T u ε}

abbrev FullSet (d : Tuning G P g hk U C n M T u ε) := ∀ v m, FullDevice (d v m)

namespace Adjustment
variable (r : Adjustment f v b) (B : FullSet f)

def fullFamily (p : Paths G D n) (h : ¬ ordinaryPath G p) :
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p := by
  rcases p with ⟨i,x⟩
  rcases i with i|⟨j,l,k⟩
  · exact False.elim (h ⟨⟨i,x⟩,rfl⟩)
  let m : Mark G := ⟨j,l⟩
  let p : Selected (pin G D m) n := ⟨⟨pin G D m k,x⟩,k,rfl⟩
  exact (B v m).arm p (r.r m p) (r.safe m p)

theorem full_at_mark (m : Mark G) (p : Selected (pin G D m) n) :
    r.fullFamily B p.val (nonordinary G m p) = (B v m).arm p (r.r m p) (r.safe m p) := by
  rcases p with ⟨⟨i,x⟩,k,hk⟩
  change pin G D m k = i at hk
  subst i
  rfl

end Adjustment

structure FullFinish (B : FullSet f) (h : Prepared G P g hk C v n T u M)
    (b : ℕ) (δ : ℝ) where
  shift : Adjustment f v b
  link : (routing G P g n).Coupling (combine h (shift.fullFamily B))
  bound : Local link δ

end
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Adjustment.full_at_mark
