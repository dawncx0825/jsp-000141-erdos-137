import UpPolarLower
namespace Erdos137.Calibration
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {H : ℝ} {x y : Fin n → ℝ} {a b : ℝ}

def orderedBox (n : ℕ) (H : ℝ) :=
  {x : Fin n → ℝ | Antitone x ∧ ∀ i, x i ∈ Set.Icc 0 H}

theorem ordered_convex : Convex ℝ (orderedBox n H) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  constructor
  · exact fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha)
      (mul_le_mul_of_nonneg_left (hy hij) hb)
  exact fun i => convex_Icc (0:ℝ) H (hx' i) (hy' i) ha hb hab

def evenDepth (n : ℕ) (H : ℝ) (k : ℕ) :=
  H - (min k (n+1):ℕ) * (H / (n+1:ℝ))

def innerPoint (n : ℕ) (H : ℝ) (i : Fin n) := evenDepth n H (i.val+1)

theorem even_range (h : 0 ≤ H) : DepthRange 0 H (evenDepth n H) := by
  have he : (n+1:ℝ)*(H/(n+1:ℝ)) = H := mul_div_cancel₀ _ (by positivity)
  have hu := div_nonneg h (by positivity : (0:ℝ) ≤ n+1)
  refine ⟨le_rfl,fun i => sub_nonneg.mpr ?_,?_,by simp [evenDepth]⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right i (n+1)) hu).trans_eq he
  intro i j hij
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast min_le_min_right (n+1) hij) hu) _

theorem center_gap (i : Fin n) :
    innerPoint n H i = H - (i.val+1:ℝ) * (H/(n+1:ℝ)) := by
  simp [innerPoint,evenDepth,min_eq_left (Nat.succ_le_succ i.isLt.le)]

theorem center_split (hH : 0 ≤ H) (hx : x ∈ orderedBox n H) :
    ∃ y ∈ orderedBox n H,
      innerPoint n H = (n+2:ℝ)⁻¹ • x + (1 - (n+2:ℝ)⁻¹) • y := by
  let w := (n+2:ℝ)⁻¹
  let h := H/(n+1:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hw' : 0 < 1-w := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hu : 0 ≤ h := by unfold h; positivity
  have h₀ : w*H ≤ h := by
    rw [show w*H = H/(n+2:ℝ) by unfold w; ring]
    exact div_le_div_of_nonneg_left hH (by positivity) (by linarith)
  have h₁ (i : Fin n) : w*H ≤ innerPoint n H i := by
    rw [center_gap]
    have he : (n+1:ℝ)*h = H := mul_div_cancel₀ _ (by positivity)
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    change w*H ≤ H - _ * h
    linarith only [h₀,he,mul_le_mul_of_nonneg_right hi hu]
  have h₂ (i : Fin n) : innerPoint n H i ≤ H-w*H := by
    rw [center_gap]
    exact sub_le_sub_left (h₀.trans (le_mul_of_one_le_left hu (by simp))) _
  let y := fun i => (innerPoint n H i - w*x i)/(1-w)
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    refine div_le_div_of_nonneg_right ?_ hw'.le
    have hij' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_right hij' hu
    rw [center_gap,center_gap]
    unfold h at *
    linarith only [hh,h₀,mul_le_mul_of_nonneg_left (hx.2 i).2 hw.le,
      mul_nonneg hw.le (hx.2 j).1]
  · intro i
    refine ⟨div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hx.2 i).2 hw.le).trans
      (h₁ i))) hw'.le,(div_le_iff₀ hw').mpr ?_⟩
    linarith only [h₂ i,mul_nonneg hw.le (hx.2 i).1]
  funext i
  change innerPoint n H i = w*x i + (1-w)*((innerPoint n H i - w*x i)/(1-w))
  rw [mul_div_cancel₀ _ hw'.ne',add_sub_cancel]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.even_range
#print axioms Erdos137.Calibration.center_split
