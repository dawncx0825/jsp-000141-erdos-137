import ScalarSourceEdges
import ScalarBilinear

/- Whichever cutoff is selected, there is a pointwise bound for the
archimedean term. The measure can incorporate the cross coefficient
and count unordered core/exterior edges once. -/
namespace Erdos137.Scalar.Sink.Request
open MeasureTheory Filter
noncomputable section
variable {S J X Y : Type} (R : Request S J X)

/-- The scalar core calculation is independent of how D changes on
the exterior at the common cutoff. -/
def extend (E : (J → ℕ) → Y → ℕ) (hm : Monotone E) (hz : E 0 = 0) :
    Request S J Y where
  tag := R.tag
  high := R.high
  H := R.H
  L := R.L
  Z := R.Z
  D := E
  mono := hm
  zero := hz
  le := R.le
  cap := R.cap

theorem bill_extend {A T : Type} [Fintype J] [Fintype S] {atom : A → T → ℝ}
    (P : Book atom J S) (D : Request S J X) (m w k : ℕ)
    (E : (J → ℕ) → Y → ℕ) (hm : Monotone E) (hz : E 0 = 0) :
    P.bill (R.extend E hm hz) (D.extend E hm hz) m w k = P.bill R D m w k := rfl

def crossCharge (D : Request S J X) (w k : ℕ) (p : S × X) : ℝ :=
  (R.sourceEdges w k (.inl p.1) (.inr p.2) +
    D.sink.edges w k (.inl p.1) (.inr p.2) : ℕ)

theorem cross_le (D : Request S J X) (hZ : D.Z = R.Z) (he : D.D = R.D)
    (w k : ℕ) (p : S × X) :
    R.crossCharge D w k p ≤ 5*(R.Z:ℝ)*R.exteriorMax p.2 := by
  have h := Nat.add_le_add (R.source_mixed w k p.1 p.2) (D.sink_mixed w k p.1 p.2)
  have hm : D.exteriorMax p.2 = R.exteriorMax p.2 := by rw [exteriorMax,he,hZ]; rfl
  rw [hm,hZ] at h
  unfold crossCharge
  exact_mod_cast (h.trans (by rw [mul_assoc]; omega))

theorem mixed_integral [MeasurableSpace S] [MeasurableSpace X] (μ : Measure (S × X))
    (D : Request S J X) (hZ : D.Z = R.Z) (he : D.D = R.D) (w k : ℕ)
    (G : S × X → ℝ) (hg : Integrable G μ)
    (hdom : ∀ᵐ p ∂μ, (R.exteriorMax p.2:ℝ) ≤ R.Z*G p)
    (hm : AEStronglyMeasurable (R.crossCharge D w k) μ) :
    Integrable (R.crossCharge D w k) μ ∧
      (∫ p, R.crossCharge D w k p ∂μ) ≤ 5*(R.Z:ℝ)^2*(∫ p, G p ∂μ) := by
  have hv : R.crossCharge D w k ≤ᵐ[μ] (fun p => 5*(R.Z:ℝ)^2*G p) := by
    filter_upwards [hdom] with p hp
    exact (R.cross_le D hZ he w k p).trans (by
      convert mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 5*(R.Z:ℝ)) using 1
      ring)
  have hg' := hg.const_mul (5*(R.Z:ℝ)^2)
  have hi : Integrable (R.crossCharge D w k) μ := by
    refine hg'.mono' hm ?_
    filter_upwards [hv] with p hp
    rw [Real.norm_of_nonneg (by unfold crossCharge; positivity)]
    exact hp
  exact ⟨hi,by rw [← integral_const_mul]; exact integral_mono_ae hi hg' hv⟩

end
end Erdos137.Scalar.Sink.Request
