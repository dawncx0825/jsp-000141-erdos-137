import ScalarTailCore

namespace Erdos137.Scalar.Sink
open Real MeasureTheory Set Filter Erdos137.Relative Erdos137.Shift.Band
noncomputable section

def inner (same : Bool) (f : ℝ → ℝ) (a u : ℝ) :=
  u⁻¹ * ∫ v in Ioi a, load same f u v

theorem core_integral (same : Bool) {f : ℝ → ℝ} {x y a b C : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (ha : y ≤ a) (hab : 2*a ≤ b) (hc : 0 ≤ C)
    (hf : Measurable f) (hb : ∀ v, a < v → 0 ≤ f v ∧ f v ≤ if b ≤ v then C else 0) :
    IntervalIntegrable (inner same f a) volume x y ∧
    (∫ u in x..y, inner same f a u) ≤ Real.log (y/x)*(C/b) := by
  have hp := hx.trans_le (hy.trans ha)
  have he (u : ℝ) (hu : u ∈ Icc x y) :
      0 ≤ inner same f a u ∧ inner same f a u ≤ u⁻¹*(C/b) := by
    have hu' := hx.trans_le hu.1
    obtain ⟨_,h₀,h₁⟩ := load_integral same (f:=f) hp (by linarith : a < b)
      hu'.le (by linarith [hu.2]) hc hf hb
    exact ⟨mul_nonneg (by positivity) h₀,mul_le_mul_of_nonneg_left h₁ (by positivity)⟩
  have hm : StronglyMeasurable (inner same f a) :=
    (measurable_id.inv.stronglyMeasurable).mul
      ((measurable_load same hf).stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioi a)))
  have hg : IntervalIntegrable (fun u => u⁻¹*(C/b)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact continuousOn_id.inv₀ (fun u hu => (hx.trans_le ((uIcc_of_le hy) ▸ hu : u ∈ Icc x y).1).ne')
  have hi : IntervalIntegrable (inner same f a) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    refine hg.1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨h₀,h₁⟩ := he u (Ioc_subset_Icc_self hu)
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  refine ⟨hi,(intervalIntegral.integral_mono_on hy hi hg (fun u hu => (he u hu).2)).trans_eq ?_⟩
  rw [intervalIntegral.integral_mul_const,integral_inv_of_pos hx (hx.trans_le hy)]

variable {X M : ℕ} {S L : Type}
  [MeasurableSpace S] [MeasurableSpace L] [Countable S] [Countable L]
  [MeasurableSingletonClass S] [MeasurableSingletonClass L]

theorem physical (R : Rule X M L) (Y : ℝ)
    (T D : Request S (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (hz : D.Z = T.Z)
    (w k : ℕ) (s : S) (t : Cell X) (b same : Bool) (hM : 2*(X:ℝ) ≤ M-1) :
    let f := fun v => T.crossCharge D w k (s,R.side b,v)
    IntervalIntegrable (inner same f X) volume (left t) (right t) ∧
      (∫ u in left t..right t, inner same f X u) ≤
        log (right t/left t)*(10*(T.Z:ℝ)^2*Fintype.card (Bool × Cell X)/((M:ℝ)-1)) := by
  intro f
  have h := bounds t
  refine core_integral same (zero_lt_one.trans_le h.1) h.2.1 h.2.2 hM
    (by positivity) ((measurable_charge R Y T D ht hd w k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))) ?_
  intro v hv
  have hp : outer R (R.side b,v) := ⟨⟨b,rfl⟩,(Nat.cast_nonneg X).trans hv.le,.inr hv.le⟩
  refine ⟨by unfold f Request.crossCharge; positivity,?_⟩
  have hv' := T.cross_le D hz (hd.trans ht.symm) w k (s,R.side b,v)
  have hb := far_bound R Y T ht (s,R.side b,v) hp
  refine (hv'.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  unfold far
  simp only
  split <;> ring

end
end Erdos137.Scalar.Sink
