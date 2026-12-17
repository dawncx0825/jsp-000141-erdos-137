import OAI.NumberTheory.Beal.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real OAI.NumberTheory.Beal
noncomputable section
namespace Erdos137.Beal

def band (q : ℝ) (h : 0 < q) (h' : q < 1) : Band :=
  ⟨1,1/q,by norm_num, (one_lt_div h).mpr h'⟩

theorem width (q : ℝ) (h : 0 < q) (h' : q < 1) :
    (band q h h').width = 1-q := by simp [Band.width, band]

theorem len (q : ℝ) (h : 0 < q) (h' : q < 1) :
    (band q h h').len = -log q := by simp [Band.len, band]

theorem thetaCost (q : ℝ) (h : 0 < q) (h' : q < 1) :
    4 * (band q h h').width * Spectral.theta (band q h h') =
      2 * (-(1-q)*(eulerMascheroniConstant + log (2*π)) -
        q * log q - (1-q)*log (1-q)) := by
  have hx : 0 < 1-q := sub_pos.mpr h'
  rw [width]
  unfold Spectral.theta
  dsimp only [band]
  rw [div_one, show 1 / q - 1 = (1-q)/q by field_simp, log_div hx.ne' h.ne',
    log_mul (mul_pos (by norm_num) Real.pi_pos).ne' (exp_pos 1).ne', log_exp,
    one_div, log_inv]
  field_simp
  ring

end Erdos137.Beal
