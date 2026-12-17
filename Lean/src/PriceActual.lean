import PriceSymm
import PriceTrace
import ShiftBilinCongr

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)

/-- Twice the polarized energy, prior to division by the absolute degree. -/
def actual (a X : ℝ) (S T : Actual E) :=
  meanArch a X S T + (galDiag hζ a X S T - galDirected a X S T - galDirected a X T S)
    + galMoments a X S T

theorem actual_comm (a X : ℝ) (S T : Actual E) :
    actual hζ a X S T = actual hζ a X T S := by
  unfold actual galDiag galMoments
  rw [meanArch_comm]
  simp_rw [localDiag_comm hζ a X S T]
  ring

include hm hg hu ha hx in
theorem actual_project (F : Rows) (T : Actual E) :
    actual hζ a X (lift hζ F) T = size hζ * bilin M a X F (project hζ T) := by
  have h := directed_project hζ hm hg hu ha hx F T
  rw [actual,meanArch_project hζ hm,galDiag_project hζ hm hg hu ha hx,h.1,h.2,
    galMoments_project hζ hm ha hx,bilin,polarized]
  ring

include hm in
theorem project_lift_eval (F : Rows) {j : ℕ} (hj : j ∈ tags M) :
    vals (project hζ (lift hζ F)) j = vals F j := by
  funext u
  have he : (∑ g ∈ fiber hζ j, (lift hζ F g).eval u) = size hζ * (F j).eval u := by
    rw [← fiber_card hζ hm hj,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun g hg => by rw [lift,(mem_filter.mp hg).2]
  rw [vals,vals,project,JumpTest.scale_eval,JumpTest.sum_eval,he,inv_mul_cancel_left₀ (fiber_pos hζ hm).ne']

include hm ha hx in
theorem bilin_project_lift (F G : Rows) :
    bilin M a X F (project hζ (lift hζ G)) = bilin M a X F G := by
  have he {j : ℕ} (hj : j ∈ tags M) := project_lift_eval hζ hm G hj
  have hh : archForm M a X F (project hζ (lift hζ G)) = archForm M a X F G := by
    let φ : E →+* ℂ := Classical.arbitrary _
    apply mul_left_cancel₀ (fiber_pos hζ hm).ne'
    rw [← galArch_project hζ hm (conjAt_spec φ),galArch_lifts hζ hm (conjAt_spec φ)]
  have hr : rankSum a X M (vals (project hζ (lift hζ G))) = rankSum a X M (vals G) :=
    sum_congr rfl fun j hj => congrArg (second a X) (he hj)
  have hl : Pair.logSum a X M (vals (project hζ (lift hζ G))) = Pair.logSum a X M (vals G) :=
    sum_congr rfl fun j hj => congrArg (first a X) (he hj)
  rw [bilin,bilin,hh,momentsForm,momentsForm,hr,hl]
  congr 2
  exact polarized_congr ha hx (fun j hj u _ => congrFun (he hj) u) (fun _ _ _ _ => rfl)

include hm hg hu ha hx in
theorem actual_lifts (F G : Rows) :
    actual hζ a X (lift hζ F) (lift hζ G) = size hζ * bilin M a X F G := by
  rw [actual_project hζ hm hg hu ha hx,bilin_project_lift hζ hm ha hx]

include hm hg hu ha hx in
theorem actual_W (F : Rows) :
    actual hζ a X (lift hζ F) (lift hζ F) / (2 * Fintype.card Gal(E/ℚ)) = W M a X F := by
  rw [actual_lifts hζ hm hg hu ha hx,W,degree hζ hm,mul_left_comm (2:ℝ),
    mul_div_mul_left _ _ (fiber_pos hζ hm).ne']

end
end Erdos137.Price
#print axioms Erdos137.Price.actual_project
#print axioms Erdos137.Price.actual_comm
#print axioms Erdos137.Price.actual_W
