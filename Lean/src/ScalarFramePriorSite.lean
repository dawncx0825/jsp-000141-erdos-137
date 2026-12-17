import ScalarFrameShadowRun

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
  {K : Type} [Field K] [NumberField K] {t : ℝ}


theorem thirds (a : Angle) {x y z : ℝ} (hx : x ∈ a.left) (hy : y ∈ a.right)
    (hz : z ∈ a.mid) : y-x ≤ 3*(y-z) ∧ y-x ≤ 3*(z-x) := by
  have hp : x < y := hx.2.trans_lt (a.left_lt_right.trans_le hy.1)
  obtain ⟨hl,hr⟩ := a.radii (r:=y-x) (r₁:=y-z) (r₂:=z-x)
    hx hy hz (sub_nonneg.mpr hp.le) (by ring) (by ring)
  have he := mul_le_mul_of_nonneg_right a.small (sub_nonneg.mpr hp.le)
  constructor <;> linarith [hl.1,hr.1]

theorem left_plane (a : Angle) (ht : 0 ≤ t) :
    ∃ p : Plane, (∀ r ∈ a.left, temp r p ≤ 3*t) ∧ (∀ r ∈ a.right, temp r p ≤ 0) ∧
      (∀ r ∈ a.mid, t ≤ temp r p) := by
  let x := a.left.lo
  let y := a.right.lo
  have h : 0 < y-x := sub_pos.mpr (a.left.lt.trans a.left_lt_right)
  let m := 3*t/(y-x)
  have hm : 0 ≤ m := by unfold m;positivity
  have he : m*(y-x) = 3*t := div_mul_cancel₀ _ h.ne'
  refine ⟨!₂[-m,m*y],?_,?_,?_⟩ <;> intro r hr <;> simp [temp]
  · linarith [mul_le_mul_of_nonneg_left (show x ≤ r from hr.1) hm]
  · linarith [mul_le_mul_of_nonneg_left (show y ≤ r from hr.1) hm]
  have hw : y-x ≤ 3*(y-r) := (thirds a a.left.lo_mem a.right.lo_mem hr).1
  linarith [mul_le_mul_of_nonneg_left hw hm]

theorem right_plane (a : Angle) (ht : 0 ≤ t) :
    ∃ p : Plane, (∀ r ∈ a.left, temp r p ≤ 0) ∧ (∀ r ∈ a.right, temp r p ≤ 3*t) ∧
      (∀ r ∈ a.mid, t ≤ temp r p) := by
  let x := a.left.hi
  let y := a.right.hi
  have h : 0 < y-x := sub_pos.mpr (a.left_lt_right.trans a.right.lt)
  let m := 3*t/(y-x)
  have hm : 0 ≤ m := by unfold m;positivity
  have he : m*(y-x) = 3*t := div_mul_cancel₀ _ h.ne'
  refine ⟨!₂[m,-m*x],?_,?_,?_⟩ <;> intro r hr <;> simp [temp]
  · linarith [mul_le_mul_of_nonneg_left (show r ≤ x from hr.2) hm]
  · linarith [mul_le_mul_of_nonneg_left (show r ≤ y from hr.2) hm]
  have hw : y-x ≤ 3*(r-x) := (thirds a a.left.hi_mem a.right.hi_mem hr).2
  linarith [mul_le_mul_of_nonneg_left hw hm]

omit [NumberField K] in
theorem product_mask (a : Angle) {x y : W.Val (fun _ => 𝓞 K)}
    (hx : W.Typed a.left x) (hy : W.Typed a.right y)
    (h₁ : W.At 0 x) (h₂ : W.At 0 y)
    {p : Plane} (hp : ∀ r ∈ a.left, temp r p ≤ 3*t) (hq : ∀ r ∈ a.right, temp r p ≤ 0)
    (hr : ∀ r ∈ a.mid, t ≤ temp r p) (hd : W.At (up (3*t)) x) :
    W.HasTapMod (output a) t 0 (x*y) :=
  World.hasTapMod_of_at ((hx.mono a.left_le).mul (hy.mono a.right_le)) (h₁.mul h₂)
    ((hd.cool_on hx (by simpa using hp)).mul (h₂.cool_on hy (by simpa using hq))) hr

end
end Erdos137.Scalar.Frame.Cold.Prior
