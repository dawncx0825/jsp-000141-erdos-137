import ScalarFar

namespace Erdos137.Scalar.Sink
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Finset MeasureTheory
noncomputable section
variable {X M : ℕ} {S L : Type} (R : Rule X M L) (Y : ℝ)

theorem measurable_rule (f : Bool × Cell X → ℕ) (i : L) :
    Measurable (fun u : ℝ => R.extend Y f (i,u)) := by
  have hb (z : Bool × Cell X) : Measurable (R.bit z i) := by
    unfold Rule.bit atom carry
    apply (measurable_of_countable Int.toNat).comp
    exact ((Int.measurable_floor.comp (by fun_prop)).sub
      (Int.measurable_floor.comp (by fun_prop))).sub (Int.measurable_floor.comp (by fun_prop))
  unfold Rule.extend Rule.value
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (Finset.measurable_fun_sum _ (fun z _ => measurable_const.mul (hb z))) measurable_const

theorem measurable_pair (a b : ℕ) {f g : ℝ → ℕ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun u => cross a b (f u) (g u)) :=
  (measurable_of_countable (fun z : ℕ × ℕ => cross a b z.1 z.2)).comp (hf.prodMk hg)

theorem measurable_phase (P : Phase S (Bool × Cell X) (L × ℝ)) (he : P.D = R.extend Y)
    (w k : ℕ) (s : S) (i : L) :
    Measurable (fun u => P.charge w k (.inl s) (.inr (i,u))) := by
  unfold Phase.charge
  apply Finset.measurable_fun_sum
  intro j _
  change Measurable (fun u => cross _ _ (P.D P.base (i,u)) (P.D (P.packet w j) (i,u)))
  rw [he]
  exact measurable_pair _ _ (measurable_rule ..) (measurable_rule ..)

theorem measurable_flow (P : Flow S (Bool × Cell X) (L × ℝ)) (he : P.D = R.extend Y)
    (w k : ℕ) (s : S) (i : L) :
    Measurable (fun u => P.edges w k (.inl s) (.inr (i,u))) :=
  (measurable_phase R Y P.toPhase he w k s i).add (measurable_phase R Y P.lower he w k s i)

variable [MeasurableSpace S] [MeasurableSpace L] [Countable S] [Countable L]
    [MeasurableSingletonClass S] [MeasurableSingletonClass L]

theorem measurable_charge (T D : Request S (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (w k : ℕ) :
    Measurable (T.crossCharge D w k) := by
  apply measurable_from_prod_countable_right
  intro s
  apply measurable_from_prod_countable_right
  intro i
  have h1 : Measurable (fun u : ℝ => T.D T.H (i,u)) := by rw [ht]; exact measurable_rule ..
  have h2 : Measurable (fun u : ℝ => T.D T.L (i,u)) := by rw [ht]; exact measurable_rule ..
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (((((measurable_pair T.Z (T.H (T.tag s)) (measurable_const (a:=0)) h1).add
      (measurable_pair (T.H (T.tag s)) (T.L (T.tag s)+T.mark s) (measurable_const (a:=0)) h2)).add
      (measurable_flow R Y T.first ht w k s i)).add
      (measurable_flow R Y T.second ht w k s i)).add (measurable_flow R Y D.sink hd w k s i))

theorem orbit_tail (T D : Request S (Bool × Cell X) (L × ℝ))
    (ht : T.D = R.extend Y) (hd : D.D = R.extend Y) (hz : D.Z = T.Z)
    (μ : Measure (S × L × ℝ)) (w k : ℕ)
    (hp : ∀ᵐ p ∂μ, outer R p.2) (htail : μ (tail S L M) ≠ ⊤) :
    Integrable (T.crossCharge D w k) μ ∧
      (∫ p, T.crossCharge D w k p ∂μ) ≤
        10*(T.Z:ℝ)^2*Fintype.card (Bool × Cell X)*μ.real (tail S L M) :=
  far_mixed_tail R Y T D ht hd hz μ w k hp htail
    (measurable_charge R Y T D ht hd w k).aestronglyMeasurable
end
end Erdos137.Scalar.Sink
