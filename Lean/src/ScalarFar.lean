import ScalarRule
import ScalarMixed
import ScalarExterior

/- Uniform bound for an actual pair of requests using a shifted rule.
The exterior measure only sees interactions in the same cluster. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Relative Erdos137.Shift.Band Finset MeasureTheory
noncomputable section
variable {X M : ℕ} {S L : Type}

def far (X M : ℕ) (p : S × L × ℝ) : ℝ :=
  if (M:ℝ)-1 ≤ p.2.2 then 2*(Fintype.card (Bool × Cell X):ℝ) else 0

theorem rule_cap (R : Rule X M L) (Y : ℝ) (Z : ℕ) (p : L × ℝ) :
    R.extend Y (fun _ => 2*Z) p ≤ 2*Z*Fintype.card (Bool × Cell X) := by
  unfold Rule.extend Rule.value
  split
  · calc
      _ ≤ ∑ _ : Bool × Cell X, 2*Z*1 :=
        sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (R.bit_one i p.1 p.2))
      _ = _ := by simp [mul_comm]
  · exact Nat.zero_le _

def outer (R : Rule X M L) (p : L × ℝ) : Prop :=
  (∃ b, p.1 = R.side b) ∧ 0 ≤ p.2 ∧ (p.2 < 1 ∨ (X:ℝ) ≤ p.2)

theorem far_bound (R : Rule X M L) (Y : ℝ)
    (T : Request S (Bool × Cell X) (L × ℝ)) (hd : T.D = R.extend Y)
    (p : S × L × ℝ) (hp : outer R p.2) : (T.exteriorMax p.2 : ℝ) ≤ T.Z*far X M p := by
  rw [Request.exteriorMax,hd,far]
  split
  · have h : ((R.extend Y (fun _ => 2*T.Z) p.2):ℝ) ≤
        2*T.Z*(Fintype.card (Bool × Cell X):ℝ) := by exact_mod_cast rule_cap R Y T.Z p.2
    exact h.trans_eq (by ring)
  · rename_i h
    obtain ⟨⟨b,hb⟩,h₀,h₁⟩ := hp
    have hz : R.extend Y (fun _ => 2*T.Z) p.2 = 0 := by
      by_cases hl : p.2.2 < 1
      · exact R.vanishes Y _ _ h₀ hl
      · rw [show p.2 = (R.side b,p.2.2) from Prod.ext hb rfl]
        exact R.gap Y _ b (by linarith) (h₁.resolve_left hl) (not_le.mp h)
    rw [hz,Nat.cast_zero,mul_zero]

theorem far_mixed [MeasurableSpace S] [MeasurableSpace (L × ℝ)]
    (R : Rule X M L) (Y : ℝ) (T D : Request S (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (hz : D.Z = T.Z)
    (μ : Measure (S × L × ℝ)) (w k : ℕ)
    (hp : ∀ᵐ p ∂μ, outer R p.2) (hg : Integrable (far X M) μ)
    (hm : AEStronglyMeasurable (T.crossCharge D w k) μ) :
    Integrable (T.crossCharge D w k) μ ∧
      (∫ p, T.crossCharge D w k p ∂μ) ≤ 5*(T.Z:ℝ)^2*(∫ p, far X M p ∂μ) :=
  T.mixed_integral μ D hz (hd.trans ht.symm) w k _ hg
    (hp.mono (fun p h => far_bound R Y T ht p h)) hm


def tail (S L : Type) (M : ℕ) := {p : S × L × ℝ | (M:ℝ)-1 ≤ p.2.2}

theorem far_mixed_tail [MeasurableSpace S] [MeasurableSpace L]
    (R : Rule X M L) (Y : ℝ) (T D : Request S (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (hz : D.Z = T.Z)
    (μ : Measure (S × L × ℝ)) (w k : ℕ)
    (hp : ∀ᵐ p ∂μ, outer R p.2) (htail : μ (tail S L M) ≠ ⊤)
    (hm : AEStronglyMeasurable (T.crossCharge D w k) μ) :
    Integrable (T.crossCharge D w k) μ ∧
      (∫ p, T.crossCharge D w k p ∂μ) ≤
        10*(T.Z:ℝ)^2*Fintype.card (Bool × Cell X)*μ.real (tail S L M) := by
  have hs : MeasurableSet (tail S L M) :=
    measurableSet_le measurable_const measurable_snd.snd
  have he : (far X M : S × L × ℝ → ℝ) =
      (tail S L M).indicator (fun _ => 2 * (Fintype.card (Bool × Cell X):ℝ)) := by
    funext p
    simp [far,tail,Set.indicator]
  have hg : Integrable (far X M) μ := by
    rw [he,integrable_indicator_iff hs]
    exact integrableOn_const htail
  obtain ⟨hi,hb⟩ := far_mixed R Y T D ht hd hz μ w k hp hg hm
  refine ⟨hi,hb.trans_eq ?_⟩
  rw [he,integral_indicator_const _ hs,smul_eq_mul]
  ring

end
end Erdos137.Scalar.Sink
