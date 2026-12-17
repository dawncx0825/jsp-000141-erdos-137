import TraceAbel
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos137.Trace
open Real Filter Topology Asymptotics MeasureTheory
noncomputable section

def dilation (f : ℝ → ℂ) (u : ℝ) := f u - (9:ℂ)*f ((1/9:ℝ)*u)
def cutLinear (u : ℝ) := if 1 < u then (log 9:ℝ) * (u:ℂ) else 0
def traceF := dilation rawFloor
def traceG (u : ℝ) := dilation rawLog u - cutLinear u

lemma traceF_eq (u : ℝ) : traceF u = (carry u:ℂ) := by
  have h := congrArg (fun x : ℝ => (x:ℂ)) (carry_eq u)
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at h
  rw [traceF,dilation,show (1/9:ℝ)*u = u/9 by ring]
  exact h.symm

lemma traceG_eq {u : ℝ} (hu : 1 < u) : traceG u = (centered u:ℂ) := by
  unfold traceG dilation rawLog cutLinear centered
  rw [show (1/9:ℝ)*u = u/9 by ring,ite_eq_left hu]
  push_cast
  rfl

lemma floorLocal (f : ℕ → ℂ) : LocallyIntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Set.Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro k hk hc
  obtain ⟨b,hb⟩ := hc.bddAbove
  obtain ⟨C,hC⟩ := ((Set.finite_Iic ⌊b⌋₊).image (fun i => ‖f i‖)).bddAbove
  refine IntegrableOn.of_bound hc.measure_lt_top
    ((measurable_of_countable f).comp Nat.measurable_floor).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  exact hC ⟨⌊x⌋₊,Nat.floor_mono (hb hx),rfl⟩

lemma rawFloorLocal : LocallyIntegrableOn rawFloor (Set.Ioi 0) :=
  floorLocal (fun n => n)

lemma rawLogLocal : LocallyIntegrableOn rawLog (Set.Ioi 0) :=
  floorLocal (fun n => log (n.factorial:ℝ))

lemma shiftedLocal (f : ℕ → ℂ) :
    LocallyIntegrableOn (fun x : ℝ => f ⌊(1/9:ℝ)*x⌋₊) (Set.Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro k hk hc
  obtain ⟨b,hb⟩ := hc.bddAbove
  obtain ⟨C,hC⟩ := ((Set.finite_Iic ⌊b⌋₊).image (fun i => ‖f i‖)).bddAbove
  refine IntegrableOn.of_bound hc.measure_lt_top
    ((measurable_of_countable f).comp (Nat.measurable_floor.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  have hp : 0 < x := hk hx
  exact hC ⟨_,Nat.floor_mono (show (1/9:ℝ)*x ≤ b by linarith [show x ≤ b from hb hx]),rfl⟩

lemma localF : LocallyIntegrableOn traceF (Set.Ioi 0) :=
  rawFloorLocal.sub ((shiftedLocal (fun n => n)).smul (9:ℂ))

lemma localG : LocallyIntegrableOn traceG (Set.Ioi 0) := by
  have hl : LocallyIntegrableOn cutLinear (Set.Ioi 0) := by
    have h : Continuous (fun u : ℝ => ((log 9:ℝ):ℂ) * (u:ℂ)) := by fun_prop
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
    intro k _ hc
    exact (h.continuousOn.integrableOn_compact hc).indicator measurableSet_Ioi
  exact (rawLogLocal.sub ((shiftedLocal (fun n => log (n.factorial:ℝ))).smul (9:ℂ))).sub hl

lemma zeroF {u : ℝ} (h : u < 1) : traceF u = 0 := by
  rw [traceF_eq,carry,Nat.floor_eq_zero.mpr h]
  simp

lemma zeroG {u : ℝ} (h : u < 1) : traceG u = 0 := by
  have hl : (1/9:ℝ)*u < 1 := by linarith
  unfold traceG dilation rawLog cutLinear
  rw [Nat.floor_eq_zero.mpr hl,Nat.floor_eq_zero.mpr h,ite_eq_right h.not_gt]
  simp

lemma smallOrigin {f : ℝ → ℂ} (h : ∀ {u}, u < 1 → f u = 0) (b : ℝ) :
    f =O[𝓝[>] 0] fun t => t ^ (-b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu
  rw [h hu,norm_zero,one_mul]
  exact norm_nonneg _

lemma growthF : traceF =O[atTop] fun u : ℝ => u^(-(0:ℝ)) := by
  refine IsBigO.of_bound 8 (Eventually.of_forall fun u => ?_)
  rw [traceF_eq,neg_zero,rpow_zero,norm_one,mul_one,Complex.norm_natCast]
  exact_mod_cast carryBound u

lemma growthG {b : ℝ} (hb : 0 < b) : traceG =O[atTop] fun u : ℝ => u^b := by
  have hl := (isLittleO_log_rpow_atTop hb).bound one_pos
  refine IsBigO.of_bound 20 ?_
  filter_upwards [hl,eventually_ge_atTop (9:ℝ)] with u h hu
  rw [traceG_eq (by linarith : 1 < u),Complex.norm_real,Real.norm_eq_abs]
  have h1 : 1 ≤ u^b := one_le_rpow (by linarith) hb.le
  have h2 := Real.le_norm_self (u^b)
  linarith [centeredBound hu,Real.le_norm_self (log u)]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.localG
#print axioms Erdos137.Trace.growthG
