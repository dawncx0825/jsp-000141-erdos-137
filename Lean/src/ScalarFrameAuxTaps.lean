import ScalarFrameFoldSweep

/- The tuple proof adapts OpenAI math d8a83e95, JetBounds/Mark.lean
(Apache 2.0) to different residue alphabets. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {Z : Type} [Finite Z] [AddCommGroup Z] {t d : ℝ}

theorem tap_reduce (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (tap (d+t) : BProbe L I (fun _ => Z)).cool d = tap t := by
  apply raw_injective
  rw [raw_cool _ hd,raw_tap (add_nonneg hd ht),Probe.shift_tap,
    add_comm d t,up_add,add_neg_cancel_right,← raw_tap ht]
  exact sup_eq_left.mpr (floor _)

variable {α : Type} [Fintype α] (F : α → Type) [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

def tuple (Q : ∀ i, BProbe L I (fun _ => F i)) : BProbe L I (fun _ => ∀ i, F i) :=
  univ.sup fun i => (Q i).pull (fun _ => Pi.evalAddMonoidHom F i)

theorem tuple_cap (Q : ∀ i, BProbe L I (fun _ => F i)) : (tuple F Q).cap = ∑ i, (Q i).cap := by
  unfold tuple
  apply le_antisymm ((cap_finset_sup_le ..).trans (sum_le_sum fun _ _ => cap_pull_le ..))
  rw [← scale_le u I,map_sum,scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X:=fun i _ => F i)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f:=fun i => (Q i).pull (fun _ => Pi.evalAddMonoidHom F i)) (mem_univ i))))).2

def auxTaps (L : Series u) (I : Sector) (d : ℝ) (δ : α → ℝ) :
    BProbe L I (fun _ => ∀ i, F i) :=
  tuple F (fun i => tap (d+δ i))

theorem aux_cap (L : Series u) (I : Sector) (δ : α → ℝ) (hd : 0 ≤ d) (hδ : ∀ i, 0 ≤ δ i) :
    ((auxTaps F L I d δ).cool d).cap = ∑ i, δ i * Real.log (Nat.card (F i)) := by
  have he : (auxTaps F L I d δ).cool d =
      tuple F (fun i => (tap (δ i) : BProbe L I (fun _ => F i))) := by
    simp only [auxTaps,tuple,cool_finset_sup,cool_pull,tap_reduce hd (hδ _)]
  rw [he,tuple_cap]
  exact sum_congr rfl fun i _ => cap_tap (hδ i)

end
end Erdos137.Scalar.Frame.Cold
