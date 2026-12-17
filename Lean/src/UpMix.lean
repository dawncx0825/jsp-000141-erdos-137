import UpResponse
import UpSplitCell

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Erdos137.Relative Erdos137.Shift.Band
open Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] (V W P Q : I → JumpTest) {X B t : ℝ}

theorem split_outer (b : Bool) (hx : 1 ≤ X) (hb : X ≤ B) (ht : B ≤ t)
    (hz : ∀ u v, 1 ≤ u → u < X → X ≤ v → v < B → netProd V W P Q u v = 0) :
    netBlock 1 X X t (archK b) V W P Q = netBlock 1 X B t (archK b) V W P Q := by
  have he (J T : JumpTest) :
      block 1 X X t (archK b) J T = block 1 X X B (archK b) J T + block 1 X B t (archK b) J T := by
    rw [block_flip,block_flip 1 X X B,block_flip 1 X B t]
    exact ends_split hb ht T _
  have hh := net_zero hx hb V W P Q hz (archK b)
  simp only [netBlock,he,sum_add_distrib] at hh ⊢
  linarith only [hh]

theorem physical_response (b : Bool) (hb : X ≤ B) (ht : B ≤ t) {u : ℝ}
    (hu : 0 < u) (hx : u < X) (g : ℝ → ℝ)
    (hg : ∀ v, X < v → g v = if v < t then -netProd V W P Q u v else 0)
    (hz : ∀ v, X < v → v < B → netProd V W P Q u v = 0) :
    integrand V W P Q b B t u = Scalar.Sink.inner b g X u := by
  rw [net_response _ _ _ _ b hu (hx.trans_le hb) ht,Scalar.Sink.inner,
    intervalIntegral.integral_of_le ht,← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico,← integral_indicator measurableSet_Ioi]
  simp only [div_eq_mul_inv]
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne B] with v hv
  by_cases h : X < v
  · rw [Set.indicator_of_mem (show v ∈ Set.Ioi X from h),load,hg v h]
    by_cases hl : B ≤ v
    · by_cases ht' : v < t
      · rw [Set.indicator_of_mem (show v ∈ Set.Ico B t from ⟨hl,ht'⟩),ite_eq_left ht',weight]
        field_simp
      simp [Set.indicator,ht']
    simp [Set.indicator,hl,hz v h (lt_of_not_ge hl)]
  have hh : ¬ B ≤ v := fun H => h (hb.trans_lt (lt_of_le_of_ne H hv.symm))
  simp [Set.indicator,hh,Set.mem_Ioi,h]

end
end Erdos137.Up
#print axioms Erdos137.Up.physical_response
