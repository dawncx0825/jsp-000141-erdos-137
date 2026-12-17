import JSP300.GraphGram
import JSP300.Proximity
import JSP300.FrameError

namespace Erdos364.ArchRoot
open Real Finset Matrix
noncomputable section

variable {ι : Type*} [Fintype ι] {t : ι → ℂ} {w : ι → ℝ}

/-- The identity term after the split-coordinate change, of trace four. -/
def initial (r ζ : ℂ) := outer (ζ-r) ζ + outer 1 (-1)

lemma initial_psd (r ζ x y : ℂ) : 0 ≤ energy (initial r ζ) x y := by
  rw [initial,energy_add,outer_energy,outer_energy]
  positivity

lemma initial_trace {r ζ : ℂ} (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0) :
    (initial r ζ).trace = 4 := by
  have h := (Directions.primitive (by norm_num) (by norm_num) hr hζ).pow_eq_one
  have h1 := Directions.unit_norm (by decide : (12:ℕ) ≠ 0) h
  have h2 : ζ-r = -ζ⁻¹ := by
    rw [eq_neg_iff_add_eq_zero]
    have hz : ζ ≠ 0 := by intro hx; simp [hx] at hζ
    field_simp
    linear_combination hζ
  rw [initial,trace_add,outer_trace,outer_trace,h2,norm_neg,norm_inv,h1]
  norm_num

def graph (r ζ : ℂ) (t : ι → ℂ) (w : ι → ℝ) :=
  initial r ζ + ∑ i, (w i:ℂ) • projector (t i)

theorem graph_trace {r ζ : ℂ} (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0) (t : ι → ℂ) (w : ι → ℝ) :
    (graph r ζ t w).trace = ↑(4 + ∑ i, w i : ℝ) := by
  rw [graph,trace_add,initial_trace hr hζ,trace_sum]
  simp [trace_smul,proj_trace]

theorem graph_lower (r ζ : ℂ) {b : ℝ} (hw : ∀ i, b ≤ w i) (x y : ℂ) :
    b * (Fintype.card ι/2:ℝ) * energy (frame t) x y ≤ energy (graph r ζ t w) x y := by
  rw [graph,energy_add,energy_sum,frame_proj,energy_scale,energy_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (initial_psd _ _ _ _))
  by_cases hc : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc
    simp
  have hc' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [← mul_assoc,show b*(Fintype.card ι/2:ℝ)*(2/Fintype.card ι)=b by field_simp,mul_sum]
  apply sum_le_sum
  intro i _
  rw [energy_scale,proj_energy]
  exact mul_le_mul_of_nonneg_right (hw i) (by positivity)

end
end Erdos364.ArchRoot
