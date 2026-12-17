import UpMeasured
import UpLeafError

namespace Erdos137.Up
open Erdos137.Shift NumberField Finset Real Filter Erdos137.Price Erdos137.Relative.Joint
open scoped Classical Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

def toll {κ : ℝ} (hk : 0 < κ) (Y : I → Parts X Z → ℝ) :=
  ∑ i, ∑ l, leafToll A.m ((D i).V l) (portion_pos l) hk (Y i l)

def offset (W : ℝ) (old : Parts X Z → ℝ) (i : I) (l : Parts X Z) :=
  portion l * W + (old l+(packet hζ 1 t ((D i).V l)).B)/(Fintype.card Gal(E/ℚ):ℝ)
    + differentSum hζ/2 - archConstant/2

def totalError (Y : I → Parts X Z → ℝ) :=
  ∑ i, ∑ l, remainderFee hζ A.m ((D i).V l) (portion l) (Y i l)

theorem toll_eq (ht : 1 ≤ t) {κ : ℝ} (hk : 0 < κ) (Y : I → Parts X Z → ℝ)
    (W : ℝ) (old : Parts X Z → ℝ)
    (he : ∀ i l, log (Y i l) = offset hζ V fee D W old i l) :
    toll hζ V U fee D A hk Y = allMarkers hζ t V fee D W old + totalError hζ V U fee D A Y := by
  unfold toll allMarkers totalError
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [leafToll_eq hζ A.m _ (portion_pos l) (A.bits i l) ((D i).bit l) ht hk,he]
  unfold offset
  rw [sub_add_cancel]
  rfl

theorem toll_bound (ht : 1 ≤ t) {β : Type} {f : Filter β} (Y : β → I → Parts X Z → ℝ)
    (hY : ∀ i l, Tendsto (fun a => Y a i l) f atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in f, ∀ {κ : ℝ} (hk : 0 < κ) (W : ℝ) (old : Parts X Z → ℝ),
      (∀ i l, log (Y a i l) = offset hζ V fee D W old i l) →
      toll hζ V U fee D A hk (Y a) ≤ allMarkers hζ t V fee D W old + δ := by
  have he : Tendsto (fun a => totalError hζ V U fee D A (Y a)) f (𝓝 0) := by
    simpa only [sum_const_zero,totalError,Function.comp_def] using
      tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun l _ =>
        (fee_limit hζ A.m ((D i).V l) (portion l)).comp (hY i l)
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with a ha
  intro κ hk W old ho
  rw [toll_eq hζ V U fee D A ht hk _ W old ho]
  exact add_le_add le_rfl ha.le

end
end Erdos137.Up
#print axioms Erdos137.Up.toll_eq
#print axioms Erdos137.Up.toll_bound
