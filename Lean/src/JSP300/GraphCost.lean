import JSP300.GraphScale
import JSP300.GraphBound
import JSP300.GraphDual

namespace Erdos364.ArchRoot
open Matrix Real
open scoped ComplexOrder
noncomputable section

def volumeCost (A : Herm2) : ℝ := log ‖A.det‖ / 2

def flagCost (A : Herm2) (u : Vec2) : ℝ :=
  volumeCost A/2 + log ‖star u ⬝ᵥ A⁻¹ *ᵥ u‖/2

variable {A : Herm2} {L D ε b : ℝ}

theorem volume_le (hp : A.PosDef) {t : ℝ}
    (ht : A.trace.re/2 ≤ exp t) : volumeCost A ≤ t := by
  have h0 : 0 ≤ A.trace.re/2 := div_nonneg (Complex.nonneg_iff.mp hp.trace_pos.le).1 (by norm_num)
  have hd := (det_upper hp).trans (pow_le_pow_left₀ h0 ht 2)
  have h := log_le_log (norm_pos_iff.mpr hp.det_pos.ne') hd
  rw [log_pow,log_exp] at h
  unfold volumeCost
  push_cast at h
  linarith

theorem flag_le (hp : A.PosDef) {t : ℝ}
    (hj : volumeCost A ≤ t + 3*ε) (hε : 0 ≤ ε)
    (hl : ∀ x y, exp (t-2*ε-2*b)*(‖x‖^2+‖y‖^2) ≤ energy A x y)
    {u : Vec2} (hu : u ≠ 0) :
    flagCost A u ≤ log (sqLen u)/2 + (b + 3*ε) := by
  have hp' := norm_pos_iff.mpr (hp.inv.dotProduct_mulVec_pos hu).ne'
  have hd := dual_upper hp (exp_pos _) hl hu
  have h0 : 0 < sqLen u := (div_pos_iff_of_pos_right (exp_pos _)).mp (hp'.trans_le hd)
  have h := log_le_log hp' hd
  rw [log_div h0.ne' (exp_pos _).ne',log_exp] at h
  unfold flagCost
  linarith

variable {ι : Type*} [Fintype ι] {t : ι → ℂ} {l : ι → ℝ} {r ζ : ℂ}

theorem graph_cost (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hk : 2 ≤ Fintype.card ι) (hε : 0 < ε) (hL : cutoff D ε < L)
    (hl : ∀ i, |l i-L| < ε) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hf : ∀ x y : ℂ, (1-b)*(‖x‖^2+‖y‖^2) ≤ energy (frame t) x y)
    (hp : (graph r ζ t (multiplier D l)).PosDef) :
    let A := graph r ζ t (multiplier D l)
    volumeCost A ≤ scaleLog (Fintype.card ι) L D + 3*ε ∧
      ∀ u : Vec2, u ≠ 0 → flagCost A u ≤ log (sqLen u)/2 + (b + 3*ε) := by
  intro A
  have hv : volumeCost A ≤ scaleLog (Fintype.card ι) L D + 3*ε := by
    apply volume_le hp
    rw [graph_trace hr hζ,Complex.ofReal_re]
    exact trace_scale hk hε hL hl
  refine ⟨hv,fun u hu => flag_le hp hv hε.le ?_ hu⟩
  intro x y
  have hm (i : ι) : exp (2*(L-ε)-D) ≤ multiplier D l i := by
    apply exp_le_exp.mpr
    linarith [(abs_lt.mp (hl i)).1]
  refine le_trans ?_ (graph_lower r ζ hm x y)
  refine (mul_le_mul_of_nonneg_right (lower_scale hk hb hb' L D ε)
    (by positivity : 0 ≤ ‖x‖^2+‖y‖^2)).trans ?_
  rw [mul_assoc _ (1-b)]
  exact mul_le_mul_of_nonneg_left (hf x y) (by positivity)

end
end Erdos364.ArchRoot
