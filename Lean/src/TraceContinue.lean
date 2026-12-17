import TraceRight
import TraceCritical
import Mathlib.Analysis.Complex.Convex

namespace Erdos137.Trace
open Filter Topology Asymptotics MeasureTheory Set Complex
noncomputable section

/-- The strip and an upper bridge to the initial half-plane. -/
def bridge := ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) ∪
  ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im})

lemma bridge_open : IsOpen bridge :=
  ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).union
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im))

lemma bridge_conn : IsPreconnected bridge := by
  apply IsPreconnected.union (1/2+I)
  · norm_num [Set.mem_setOf_eq]
  · norm_num [Set.mem_setOf_eq]
  · exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  · exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected

lemma bridge_pos {s : ℂ} (hs : s ∈ bridge) : 0 < s.re :=
  hs.elim (fun h => h.1) (fun h => h.1)

lemma bridge_ne {s : ℂ} (hs : s ∈ bridge) : s ≠ 1 := by
  rintro rfl
  simp [bridge] at hs

lemma analyticFactor : AnalyticOnNhd ℂ factor bridge := by
  apply DifferentiableOn.analyticOnNhd _ bridge_open
  intro s hs
  have hn : s ≠ 0 := fun h => by have := bridge_pos hs; simp [h] at this
  exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
    (differentiableAt_id.const_cpow (Or.inl (by norm_num : ((1/9:ℝ):ℂ) ≠ 0))))).div
      differentiableAt_id hn |>.differentiableWithinAt

lemma bridge_unique {f : ℝ → ℂ} (hl : LocallyIntegrableOn f (Ioi 0))
    (hz : ∀ {u}, u < 1 → f u = 0) (hg : ∀ b : ℝ, 0 < b → f =O[atTop] (fun t => t^b))
    {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g bridge)
    (he : ∀ s : ℂ, 2 < s.re → HasMellin f (-s) (g s))
    {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) : HasMellin f (-s) (g s) := by
  have ht (z : ℂ) (hp : 0 < z.re) : (-z).re < -(z.re/2) := by rw [neg_re]; linarith
  have ho (z : ℂ) (hp : 0 < z.re) :
      f =O[atTop] (fun t => t^(-(-(z.re/2)))) := by
    rw [neg_neg]
    exact hg _ (by linarith)
  have hb (z : ℂ) : -z.re-1 < (-z).re := by rw [neg_re]; linarith
  refine ⟨mellinConvergent_of_isBigO_rpow hl (ho s hs) (ht s hs) (smallOrigin hz _) (hb s),?_⟩
  have hA : AnalyticOnNhd ℂ (fun z => mellin f (-z)) bridge := by
    apply DifferentiableOn.analyticOnNhd _ bridge_open
    intro z h
    have hp := bridge_pos h
    exact ((mellin_differentiableAt_of_isBigO_rpow hl (ho z hp) (ht z hp)
      (smallOrigin hz _) (hb z)).comp z differentiableAt_id.neg).differentiableWithinAt
  have hm : (3:ℂ)+I ∈ bridge := Or.inr (by norm_num [mem_setOf_eq])
  have ht' : (2:ℝ) < ((3:ℂ)+I).re := by norm_num
  have hev : (fun z => mellin f (-z)) =ᶠ[𝓝 (3+I)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ht'] with z h using (he z h).2
  exact hA.eqOn_of_preconnected_of_eventuallyEq ha bridge_conn hm hev (Or.inl ⟨hs,hu⟩)

lemma zeta_analytic : AnalyticOnNhd ℂ riemannZeta bridge := by
  apply DifferentiableOn.analyticOnNhd _ bridge_open
  exact fun _ h => (differentiableAt_riemannZeta (bridge_ne h)).differentiableWithinAt

theorem traceF_strip {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) :
    HasMellin traceF (-s) (factor s * riemannZeta s) := by
  refine bridge_unique localF zeroF ?_ (analyticFactor.mul zeta_analytic)
    (fun _ h => traceF_right h) hs hu
  intro b hb
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [traceF_eq,Complex.norm_natCast]
  have hc : (carry t:ℝ) ≤ 8 := by exact_mod_cast carryBound t
  linarith [Real.one_le_rpow ht hb.le, Real.le_norm_self (t^b)]

theorem traceG_strip {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) :
    HasMellin traceG (-s) (factor s * (-deriv riemannZeta s) - (Real.log 9:ℝ)/(s-1)) := by
  have hA : AnalyticOnNhd ℂ (fun z : ℂ => ((Real.log 9:ℝ):ℂ)/(z-1)) bridge :=
    fun z hz => analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (bridge_ne hz))
  exact bridge_unique localG zeroG (fun _ h => growthG h)
    ((analyticFactor.mul zeta_analytic.deriv.neg).sub hA) (fun _ h => traceG_right h) hs hu

end
end Erdos137.Trace
#print axioms Erdos137.Trace.traceF_strip
#print axioms Erdos137.Trace.traceG_strip
