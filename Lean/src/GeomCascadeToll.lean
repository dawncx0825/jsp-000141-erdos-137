import GeomCascadeIntegral
import GeomCascadeRead
import OAI.NumberTheory.Beal.Sensor.Toll
import OAI.NumberTheory.Beal.Sensor.Measure

/- Finite-alphabet defect calculation in the actual profile calculus.
   Individual defects need not be log-Haar integrable at infinity. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter MeasureTheory Asymptotic Finset Sensor

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ) [L.WindowLaws] [Bose] {a : ℝ} {f g : ℝ → ℝ}

omit [L.WindowLaws] in
theorem finite_integral (I : Sector) (hf : Radial a f) (i : L.I) :
    Integrable (fun r => f r - a) ((L.lab i).μ I (L.b i)) :=
  hf.integrable (μ_ae_pos ..) (fun _ => (L.lab i).bose.μ_Ici_lt_top I (L.b i))

omit [L.WindowLaws] in
theorem finite_gap (I : Sector) (hf : Radial a f) (hg : Radial a g) (i : L.I) :
    Integrable (fun r => max 0 (f r - g r)) ((L.lab i).μ I (L.b i)) := by
  have h := (finite_integral L I (hg.sup hf) i).sub' (finite_integral L I hg i)
  simpa only [sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self] using h

theorem view_toll (c : Cut) (hf : Radial a f) (hg : Radial a g) :
    (L.view c .id a f).defect (L.view c .id a g) =
      toll L c.J (fun r => max 0 (f r - g r)) := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ c.le,
    Probe.defect, L.win_sup hf hg]
  rw [← sub_sub_sub_cancel_right _ _ (Probe.tap (up a) : Probe L.series c.J L.R).len,
    ← Probe.cap, ← Probe.cap, L.win_cap_μ (hf.sup hg), L.win_cap_μ hg,
    ← mk_sub, toll]
  simp only [LocalModel.μShape_id]
  congr 1
  funext j
  rw [← integral_sub (finite_integral L c.J (hf.sup hg) j.1) (finite_integral L c.J hg j.1)]
  simp only [sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self, max_comm]

variable {n : ℕ} {F G : ℕ → ℝ → ℝ}
theorem sum_view_toll (c : Cut) (hf : ∀ i < n, Radial a (F i)) (hg : ∀ i < n, Radial a (G i)) :
    (∑ i ∈ range n, (L.view c .id a (F i)).defect (L.view c .id a (G i))) =
      toll L c.J (fun r => ∑ i ∈ range n, max 0 (F i r - G i r)) := by
  have h := sum_congr (rfl : range n = range n) (fun i hi =>
    view_toll L c (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi)))
  refine h.trans ?_
  unfold toll
  rw [← mk_sum]
  congr 1
  funext j
  exact (integral_finsetSum _ (fun i hi =>
    finite_gap L c.J (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi)) j.1)).symm

theorem toll_defect (c : Cut) (hf : ∀ i < n, Radial a (F i)) (hg : ∀ i < n, Radial a (G i))
    {base : ℝ → ℝ} (hbase : Radial 0 base) {l δ : ℕ → ℝ} (hl : ∀ i < n, 0 < l i)
    {u B : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ B)
    (hd : ∀ r, 0 < r → (∑ i ∈ range n, max 0 (F i r - G i r)) +
      correction l δ n r ≤ base r + 2 * budget u B l n r) :
    (∑ i ∈ range n, (L.view c .id a (F i)).defect (L.view c .id a (G i))) - toll L c.J base ≤
      Asymptotic.const L.U (4*n*B*u - c.J.mass * (∑ i ∈ range n, δ i / l i)) := by
  rw [sum_view_toll L c hf hg, toll, toll, ← mk_sub, ← mk_const, mk_le]
  intro η hη
  have hz :=
    zoom_defect L.lab c.J L.tendsto_b hl hu hb
    (f := fun _ r => ∑ i ∈ range n, max 0 (F i r - G i r)) (g := fun _ => base)
    (Eventually.of_forall fun k => integrable_finsetSum _ fun i hi =>
      finite_gap L c.J (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi)) k)
    (Eventually.of_forall fun _ => integral_ready _ _ _ hbase)
    (Eventually.of_forall fun _ => (μ_ae_pos ..).mono hd) hη
  exact L.tendsto_fst.eventually hz

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.toll_defect
