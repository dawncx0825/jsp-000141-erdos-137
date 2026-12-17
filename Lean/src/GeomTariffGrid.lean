import GeomTariffSheet

/- Three local estimates per independent product of dilated tests,
   with a single finite comparison paying for all its columns. -/
noncomputable section
namespace Erdos137.Relative.Joint.Common
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Gauss NumberField Newton Cone Finset
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {κ : ℝ} (U : Common E)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J]

structure Estimate (T : Test E A) (Y : Rows E A) (V : Finset (FinPlace E))
    (hk : 0 < κ) (q : J → Factor) (F ε : ℝ) where
  sheet : U.Sheet κ
  thermal : ∀ v ∈ V,
    (∑ j, (q j).val * U.localGap T v hk (q j)) + (∑ j, (q j).val) * Y.finiteDebt v ≤
      sheet.probe.localLoss v + ε
  shifted : sheet.probe.shifted ≤ (∑ j, (q j).val * U.coldGap T κ (q j)) +
    sheet.probe.correction + ε
  charges : sheet.probe.norms + sheet.probe.penalty V + sheet.probe.correction ≤
    (∑ j, (q j).val) * (F + Y.archDebt) + ε

variable {U} {T : Test E A} {Y : Rows E A} {V : Finset (FinPlace E)}
  {hk : 0 < κ} {q : J → Factor} {F ε : ℝ}

theorem Estimate.finite (H : U.Estimate T Y V hk q F ε) (hV : (Y.test hk).Covered V) :
    (∑ v ∈ V, v.place.weight * (∑ j, (q j).val * U.localGap T v hk (q j))) +
      (∑ j, (q j).val) * Y.archDebt ≤ H.sheet.probe.debit V + mass V * ε := by
  rw [← Y.cancel hk hV,Finset.mul_sum,← sum_add_distrib]
  unfold mass
  rw [Finset.sum_mul]
  change _ ≤ (∑ v ∈ V, v.place.weight * H.sheet.probe.localLoss v) + _
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [mul_left_comm (∑ j, (q j).val),← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (H.thermal v hv) v.place.weight_pos.le

theorem Estimate.bound [IsTotallyComplex E] (H : U.Estimate T Y V hk q F ε)
    (hV : (Y.test hk).Covered V) :
    (∑ j, (q j).val * Pool.gap U.Z U.P.v₀ T V hk (q j)) ≤
      (∑ j, (q j).val) * F + (mass V + 2)*ε := by
  rw [U.gap_sum T V hk q]
  linear_combination H.finite hV + H.sheet.probe.bound hk V + H.shifted + H.charges

end Erdos137.Relative.Joint.Common
#print axioms Erdos137.Relative.Joint.Common.Estimate.bound
