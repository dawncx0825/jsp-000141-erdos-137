import PriceTapRows

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} (I : Sector)
  {β B : Type} [Finite β] [CommRing B] [Finite B] {v : ℝ}
  (A : BProbe L I (fun _ => β → B))

def readsAt (v : ℝ) (r : Form B β) : Prop :=
  (tap v : BProbe L I (fun _ => B)).pull (fun _ => r.toAddMonoidHom) ≤ A

theorem reads_stable (hv : 0 ≤ v) :
    (tap v : BProbe L I (fun _ => B)).Stable := by
  intro c
  exact (le_tap hv).mpr ((ceil_tap hv).pull hv _)

theorem reads_span (hv : 0 ≤ v) {S : Set (Form B β)} (hs : ∀ i ∈ S, readsAt I A v i)
    (r : Form B β) (hr : r ∈ Submodule.span B S) : readsAt I A v r := by
  let Q := (tap v : BProbe L I (fun _ => B))
  let H := knownForms I Q A (reads_stable I hv)
  have hle : Submodule.span B S ≤ H := Submodule.span_le.mpr (fun i hi => hs i hi)
  exact hle hr

theorem reads_sum {J : Type} [Fintype J] (hv : 0 ≤ v) (r : J → Form B β) (x : J → B)
    (h : ∀ i, x i ≠ 0 → readsAt I A v (r i)) :
    readsAt I A v (∑ i, x i • r i) := by
  let H := knownForms I (tap v) A (reads_stable I hv)
  change ∑ i, x i • r i ∈ H
  refine H.sum_mem fun i _ => ?_
  by_cases he : x i = 0
  · rw [he,zero_smul]; exact H.zero_mem
  exact H.smul_mem _ (h i he)

variable {K : Type} [Field K] [NumberField K] {α : Type}
variable (m : ℕ) [NeZero m] (S : Finset α) (C : α → β → 𝓞 K) (δ : α → ℝ)

theorem reads_row [Fintype β] {i : α} (hi : i ∈ S) (hv : v ≤ δ i) :
    readsAt I (tapRows (L:=L) I m S C δ) v (modForm m (C i)) :=
  Finset.le_sup_of_le (f:=fun i => (tap (δ i) : BProbe L I (fun _ => ModO K m)).pull
    (fun _ => (modForm m (C i)).toAddMonoidHom)) hi (pull_mono _ (tap_mono hv))

end
end Erdos137.Price
#print axioms Erdos137.Price.reads_sum
