import PriceNetProfit

/- Generalizing OAI JetBounds.Mark.cap_tuple to the varying prism alphabet. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α : Type} [Fintype α] {D : Band}

def stripBundle (f : α → Strip b) := univ.sup fun i => (T.F I (f i)).pull (axis T i)

theorem stripBundle_cap (f : α → Strip b) :
    (stripBundle T I f).cap = ∑ i, (T.F I (f i)).cap := by
  apply le_antisymm ((cap_finset_sup_le ..).trans (sum_le_sum fun _ _ => cap_pull_le ..))
  rw [← scale_le u I,map_sum,scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X:=fun (_ : α) i => T.X i)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f:=fun i => (T.F I (f i)).pull (axis T i)) (mem_univ i))))).2

variable [DecidableEq α] (a : α → P.R) (s : Jets.Slot p K)

theorem stripBundle_loss (ha : ∀ i, P.isTeich (a i)) (hn : ∀ i, a i ≠ 0)
    (f : α → Strip b) (hf : ∀ i, (f i).High D (P.w s (a i))) :
    (stripBundle T I f).cap - ((stripBundle T I f).pull (matrixAct T (diagonal a))).cap =
      ∑ i, (b.n:ℝ) * (Module.finrank ℚ K * (P.w s (a i) * D.width)) := by
  have he : (stripBundle T I f).pull (matrixAct T (diagonal a)) =
      stripBundle T I (fun i => (f i).tilt (P.w s (a i))) := by
    rw [stripBundle,pull_finset_sup,stripBundle]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [matrix_pull_diag,T.star_F I s (ha i) (hn i)]
  rw [he,stripBundle_cap,stripBundle_cap,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [T.cap_F,T.cap_F,← mul_sub,← mul_sub,
    Strip.area_sub_tilt_eq (hf i) (P.w_nonneg ..)]

theorem stripBundle_defect (ha : ∀ i, P.isTeich (a i)) (hn : ∀ i, a i ≠ 0)
    (f : α → Strip b) (hf : ∀ i, (f i).High D (P.w s (a i)))
    {g : Strip b} (hle : ∀ i, f i ≤ g) (hg : g.On D)
    {A : BProbe L I (prismTuple T α)} (hA : A ≤ wholeStrip T I α g) :
    A.defect (stripBundle T I f) ≤ (A.pull (matrixAct T (diagonal a))).cap := by
  have hu (i) : g.High D (P.w s (a i)) :=
    ⟨hg,fun r hr => ((hf i).2 r hr).trans (mul_le_mul_of_nonneg_left
      (hle i r) (D.mem_pos hr).le)⟩
  have hF : stripBundle T I f ≤ wholeStrip T I α g :=
    Finset.sup_mono_fun fun i _ => pull_mono _ (T.F_mono I (hle i))
  have hx := pull_loss_mono (matrixAct T (diagonal a)) (sup_le hA hF)
  rw [show wholeStrip T I α g = stripBundle T I (fun _ : α => g) from rfl,
    stripBundle_loss T I a s ha hn _ hu,← stripBundle_loss T I a s ha hn f hf,pull_sup] at hx
  rw [defect]
  linarith only [hx,cap_sup_le (A.pull (matrixAct T (diagonal a)))
    ((stripBundle T I f).pull (matrixAct T (diagonal a)))]

end
end Erdos137.Price
#print axioms Erdos137.Price.stripBundle_defect
