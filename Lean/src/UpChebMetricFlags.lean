import UpChebMetricRows

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
  (b : J → ℝ) (R : J → Coordinates n J → E) (z : J → ℕ)
  (A : Coordinates n J → Coordinates n J → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (o : Option J → ℕ)
local notation "C" => Coordinates n J
local notation "G" => GraphIndex J (Coordinates n J)
local notation "B₀" => Up.pick (prevMap o none) (Fin (n+1))

def quotientLog (w : InfinitePlace E) {d : ℕ} (U : Matrix (Fin d) C ℂ) :=
  logNorm (pricedTest (widths C b) (weightedRows w b R z A hi) (Up.stack (B₀) U))

def lengthAt (w : InfinitePlace E) (P : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin (n+1)) :=
  quotientLog b R z A hi o w (Frame.mark J (depth_le i true) P) -
  quotientLog b R z A hi o w (Frame.mark J (depth_le i false) P)

def weightedLengths (P : InfinitePlace E → Matrix (Fin 2) (Fin 2) ℂ) :=
  ∑ w : InfinitePlace E, (w.mult:ℝ) *
    ∑ i, centered n i.val * lengthAt b R z A hi o w (P w) i

def localBill (f : Flag F) :=
  f.w * weightedLengths b R z A hi o (fun w => complexFlag E f w.embedding)

theorem swept_quotient (s : PrefixSum (InfinitePlace E) C) :
    sweptLengths b R z A hi (quotientTerms (B₀) s) =
      ∑ i, s.coeff i * (quotientLog b R z A hi o (s.point i) (s.row i) -
        logNorm (pricedTest (widths C b) (weightedRows (s.point i) b R z A hi) (B₀))) := by
  rw [quotientTerms,swept_bundle,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,quotientLog]
  ring!

set_option maxHeartbeats 800000 in
theorem swept_flags {T : Type} [Fintype T] (v : T → InfinitePlace E) (W : T → ℝ)
    (P : T → Matrix (Fin 2) (Fin 2) ℂ) :
    sweptLengths b R z A hi (quotientTerms (B₀) (Frame.flags n J v W P)) =
      ∑ x, W x * ∑ i, centered n i.val * lengthAt b R z A hi o (v x) (P x) i := by
  rw [swept_quotient,Frame.flags]
  let e := (Fintype.equivFin (T × Fin (n+1) × Bool)).symm
  let U (x : T × Fin (n+1) × Bool) := (if x.2.2 then W x.1 else -W x.1) *
    centered n x.2.1.val * (quotientLog b R z A hi o (v x.1)
      (Frame.mark J (depth_le x.2.1 x.2.2) (P x.1)) -
      logNorm (pricedTest (widths C b) (weightedRows (v x.1) b R z A hi) (B₀)))
  refine (Equiv.sum_comp e U).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,U,ite_true,Bool.false_eq_true,ite_false,lengthAt]
  ring

variable {r : 𝓞 F} (hr : r^2=3) (a : ℕ) (q : E) (j : FinitePlace E → Fin 12)
  (hu : (algebraMap F E (r:F))^2=3) (S : Finset (FinPlace E))
local notation "fl" => mixedFlag a r hr q j

theorem sites_sum (L : FinitePlace E → InfinitePlace E → ℝ) :
    (∑ v ∈ represented E a, StableBase.mass a v * ∑ w : InfinitePlace E,
      (w.mult:ℝ) * L v w) =
    ∑ x : Sites E a, weightAt a x * L x.1.val x.2 := by
  rw [← sum_attach (represented E a),attach_eq_univ,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change (measure v.val * scaleW a (place v.val).resPrime) * ((w.mult:ℝ) * L v.val w) =
    (measure v.val * (scaleW a (place v.val).resPrime * w.mult)) * L v.val w
  ring

theorem local_eq (v : FinPlace E) :
    localBill b R z A hi o (fl v) = (fl v).w *
      weightedLengths b R z A hi o (basisRows hu (j v.mathlib)) := by
  by_cases hv : v.resPrime.val^2 ∣ a
  · exact congrArg ((fl v).w * ·) (congrArg (weightedLengths b R z A hi o)
      (funext (active hr a q j hu v hv)))
  rw [localBill,show (fl v).w = 0 from inactive_zero a hv,zero_mul,zero_mul]

theorem aggregate (hs : baseSupport E a ⊆ S) :
    (∑ v ∈ S, v.place.weight * localBill b R z A hi o (fl v)) =
    ∑ v ∈ represented E a, StableBase.mass a v *
      weightedLengths b R z A hi o (basisRows hu (j v)) := by
  refine Eq.trans ?_ (weighted_sum hr a q j S hs
    (fun v => weightedLengths b R z A hi o (basisRows hu (j v))))
  unfold Up.weighted
  exact sum_congr rfl fun v _ => congrArg (v.place.weight * ·) (local_eq b R z A hi o hr a q j hu v)

set_option maxHeartbeats 600000 in
theorem assembled :
    (measuredScale n b R z A hi (scheduled hu a j n o)).flags =
    ∑ v ∈ represented E a, StableBase.mass a v *
      weightedLengths b R z A hi o (basisRows hu (j v)) := by
  simp only [measuredScale,scheduled,graph,actualMetric,Frame.metric]
  rw [swept_flags]
  simp only [weightedLengths,rowsAt]
  exact (sites_sum (E:=E) a (fun v w =>
      ∑ i : Fin (n+1), centered n i.val * lengthAt b R z A hi o w (basisRows hu (j v) w) i)).symm

theorem total (hs : baseSupport E a ⊆ S) :
    (∑ v ∈ S, v.place.weight * localBill b R z A hi o (fl v)) =
      ((scheduled hu a j n o).scale (fun w => rawGraph w b R z A) z 1).flags :=
  (aggregate b R z A hi o hr a q j hu S hs).trans
    ((assembled b R z A hi o a j hu).symm.trans
      (congrArg GraphScale.flags (measured_eq hu a j n o b R z A hi)))

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.total
