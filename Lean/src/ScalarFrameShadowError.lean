import ScalarFrameShadowRoot

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
  {Y : P → ℝ} {ℓ : ℝ}


variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}
  (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (hY : ∀ l, 0 ≤ Y l)


def rate (m H R ℓ : ℝ) := H * m * (2*R+48) * Real.exp (-ℓ/4)

theorem overhead_le (a : Angle) {m H R r : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hh' : h ≤ H) (hr : 0 ≤ r) (hr' : r ≤ R) (hℓ : 0 ≤ ℓ) :
    overhead (output a) m h r ℓ ≤ rate m H R ℓ := by
  have ha : a.mid.mass ≤ 1 := by rw [a.mass_mid,a.omega_eq]; nlinarith [a.pos,a.small]
  have h0 : 0 ≤ a.all.hi - a.all.lo := sub_nonneg.mpr a.all.lt.le
  have h1 : r + 14 + 4*(a.all.hi-a.all.lo) ≤ R+14+4*2 := by
    linarith [a.all_lo,a.all_hi]
  have h2 : Real.exp (-ℓ) ≤ Real.exp (-ℓ/4) := Real.exp_le_exp.mpr (by linarith)
  have hp := hh.trans hh'
  have hq := hr.trans hr'
  unfold overhead fee rate
  change a.mid.mass*h*(m*(4*Real.exp (-ℓ))) +
    2*(h*m*(r+14+4*(a.all.hi-a.all.lo))*Real.exp (-ℓ/4)) ≤ _
  calc
    _ ≤ 1*H*(m*(4*Real.exp (-ℓ/4))) +
      2*(H*m*(R+14+4*2)*Real.exp (-ℓ/4)) := by
        apply add_le_add <;> gcongr
    _ = _ := by ring

theorem level_mono (hh : 0 ≤ h) {u v : ℕ} (hu : u ≤ v) :
    levelTop h u ≤ levelTop h v :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) hh

set_option maxHeartbeats 750000 in
include hY in
theorem Circuit.error_bound (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (hy : ∀ l t i, Within b (Y l) (x l t i))
    {H R : ℝ} (hH : levelTop h (d+T.card) ≤ H) (hR : C.width b Y ℓ ≤ R) :
    (C.run b hh hs ht).work.err ≤ (gateCount C:ℝ) *
      rate (Nat.card (Fin n × S)) H R ℓ := by
  induction C generalizing X with
  | leaf =>
    change (0:ℝ) ≤ (↑(0:ℕ):ℝ) * _
    simp
  | @gate d T U a he hd C D B ih ik =>
    let V := C.run b hh hs ht
    let W := D.run b hh hs (through_typed ht V.work)
    let f := Runtime.product a V W B
    change C.width b Y ℓ+D.width b Y ℓ+increment b B+ℓ+ℓ+ℓ ≤ R at hR
    have hC := C.width_nonneg b hY hs
    have hD := D.width_nonneg b hY hs
    have hB := increment_nonneg b B
    have hr : radius b f ≤ C.width b Y ℓ + D.width b Y ℓ + increment b B := by
      refine radius_le b f (add_nonneg (add_nonneg hC hD) hB) fun z j => ?_
      exact within_product b B (C.output_bound b hh hs hY ht hy (W.work.proj z))
        (D.output_bound b hh hs hY (through_typed ht V.work)
          (fun l s => hy l (V.work.proj s)) z) j
    rw [card_union_of_disjoint hd] at hH
    have hc := gateCount_card C
    have hu := gateCount_card D
    have hv := ih ht hy ((level_mono hh (by omega)).trans hH) (by linarith)
    have hw := ik (through_typed ht V.work) (fun l s => hy l (V.work.proj s))
      ((level_mono hh (by omega)).trans hH) (by linarith)
    let m : ℝ := Nat.card (Fin n × S)
    have hm := overhead_le a (m:=m) (by unfold m;positivity) (Runtime.level_nonneg hh d)
      ((level_mono hh (by omega)).trans hH) (radius_nonneg b f) (R:=R) (by linarith) hs
    change overhead (output a) m (levelTop h d) (radius b f) ℓ + (W.work.err+V.work.err) ≤
      ↑(gateCount C+gateCount D+1) * rate m H R ℓ
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,add_comm,add_comm W.work.err]
    exact add_le_add (add_le_add hv hw) hm

end
end Erdos137.Scalar.Frame.Cold.Shadow
