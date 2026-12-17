import ScalarFrameCarryTerms
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


def interpolate (a : Angle) (u v : ℝ) := (u+v)/2 - a.η/2*|u-v|

theorem plane (a : Angle) (u v : ℝ) :
    ∃ p : Plane, (∀ r ∈ a.left, temp r p ≤ u) ∧ (∀ r ∈ a.right, temp r p ≤ v) ∧
      ∀ r ∈ a.mid, interpolate a u v ≤ temp r p := by
  unfold interpolate
  rcases le_total v u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    let x := a.left.lo
    let y := a.right.lo
    have hd : 0 < y-x := sub_pos.mpr (a.left.lt.trans a.left_lt_right)
    let m := (u-v)/(y-x)
    have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr h) hd.le
    have he : m*(y-x) = u-v := div_mul_cancel₀ _ hd.ne'
    refine ⟨!₂[-m,v+m*y],?_,?_,?_⟩ <;> intro r hr <;> simp [temp]
    · linarith only [he,mul_le_mul_of_nonneg_left (show x ≤ r from hr.1) hm]
    · linarith only [mul_le_mul_of_nonneg_left (show y ≤ r from hr.1) hm]
    have hl : (1-a.η)/2*(y-x) ≤ y-r :=
      (a.radii (r:=y-x) (r₁:=y-r) (r₂:=r-x) a.left.lo_mem a.right.lo_mem hr
        hd.le (by ring) (by ring)).1.1
    linarith only [he,congrArg (a.η * ·) he,mul_le_mul_of_nonneg_left hl hm]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  let x := a.left.hi
  let y := a.right.hi
  have hd : 0 < y-x := sub_pos.mpr (a.left_lt_right.trans a.right.lt)
  let m := (v-u)/(y-x)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr h) hd.le
  have he : m*(y-x) = v-u := div_mul_cancel₀ _ hd.ne'
  refine ⟨!₂[m,u-m*x],?_,?_,?_⟩ <;> intro r hr <;> simp [temp]
  · linarith only [mul_le_mul_of_nonneg_left (show r ≤ x from hr.2) hm]
  · linarith only [he,mul_le_mul_of_nonneg_left (show r ≤ y from hr.2) hm]
  have hl : (1-a.η)/2*(y-x) ≤ r-x :=
    (a.radii (r:=y-x) (r₁:=y-r) (r₂:=r-x) a.left.hi_mem a.right.hi_mem hr
      hd.le (by ring) (by ring)).2.1
  linarith only [he,congrArg (a.η * ·) he,mul_le_mul_of_nonneg_left hl hm]

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
