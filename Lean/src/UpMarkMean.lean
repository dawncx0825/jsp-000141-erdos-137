import UpMarkMatrix
import UpInfWeight
import UpSplitPull

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar NumberField Real Finset
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {r q ζ : K} (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
  [Algebra (base r) L] [Algebra (point r q) L] [IsScalarTower (base r) (point r q) L]

def markAdjustment (r q : K) :=
  ∑ v ∈ markSet (1 : Gal((point r q)/(base r))),
    delta v 1 (generator r q) / degree (point r q)

theorem mark_mean_down (r q ζ : K) :
    (∑ v : InfinitePlace (point r q), (Place.inf v).weight *
      metricLog ζ v 1 (generator r q)) =
    markHeight ζ (1 : Gal((point r q)/(base r))) + markAdjustment r q := by
  rw [markHeight,metricHeight,show mark (1 : Gal((point r q)/(base r))) =
    generator r q from rfl,markAdjustment,sub_add_cancel,sum_div]
  exact sum_congr rfl fun v _ => div_mul_eq_mul_div _ _ _

set_option maxHeartbeats 1500000
include hr hζ in
theorem mark_mean (g : Gal(L/(base r))) :
    let u := algebraMap (base r) L (integralRoot hr)
    let a := algebraMap (point r q) L (generator r q)
    (∑ v : InfinitePlace L, (v.mult:ℝ)*marksLog u a v (g,true)) =
      degree L * (markHeight ζ (1 : Gal((point r q)/(base r))) + markAdjustment r q) := by
  intro u a
  let j : point r q →+* L := g.symm.toAlgHom.toRingHom.comp (algebraMap (point r q) L)
  have hj : j (rootAt r q) = u := by
    change g.symm (algebraMap (point r q) L (rootAt r q)) = u
    rw [← integralRoot_map q hr,← IsScalarTower.algebraMap_apply,AlgEquiv.commutes]
  have hu : u^2 = 3 := by rw [← hj,← map_pow,rootAt_sq q hr,map_ofNat]
  have hs (v : InfinitePlace L) :
      marksLog u a v (g,true) = metricLog ζ (v.comap j) 1 (generator r q) := by
    have hb : (Frame.root u v)^2-v.embedding (j (rootAt r q))*Frame.root u v+1=0 :=
      by rw [hj]; exact Frame.root_eq hu v
    have h := split_pull (y:=generator r q) j v hb (embeddingRoot_eq hζ (v.comap j))
    rw [hj] at h
    unfold marksLog metricLog
    rw [map_one,← h]
    rfl
  rw [← mark_mean_down,← inf_comap j,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [hs,← mul_assoc]
  change _ = degree L * ((v.mult:ℝ) / degree L) * _
  have hd : degree L ≠ 0 := by unfold degree; exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=L)).ne'
  rw [mul_div_cancel₀ _ hd]

end
end Erdos137.Up
#print axioms Erdos137.Up.mark_mean
