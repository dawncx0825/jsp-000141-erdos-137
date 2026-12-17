import JSP300.FrameError

namespace Erdos364.ArchRoot
open Real Finset
noncomputable section

/-- The scale absorbs the factor k/2 and the metric rescaling. -/
def scaleLog (k : ℕ) (L D : ℝ) := 2*L-D+log ((k:ℝ)/2)

def cutoff (D ε : ℝ) := (log (2/ε)+D)/2

variable {k : ℕ} {L D ε b : ℝ}

theorem scale_eq (hk : 2 ≤ k) (L D : ℝ) :
    exp (scaleLog k L D) = exp (2*L-D)*((k:ℝ)/2) := by
  rw [scaleLog,exp_add,exp_log (by positivity)]

theorem absorb_initial (hk : 2 ≤ k) (hε : 0 < ε) (hL : cutoff D ε < L) :
    2 + exp (scaleLog k L D + 2*ε) ≤ exp (scaleLog k L D + 3*ε) := by
  have h1 : 1 ≤ (k:ℝ)/2 := by
    have h2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  have haux : 2/ε ≤ exp (scaleLog k L D + 2*ε) := by
    rw [← log_le_iff_le_exp (by positivity)]
    unfold cutoff at hL
    unfold scaleLog
    linarith [log_nonneg h1]
  have ht := (div_le_iff₀ hε).mp haux
  rw [show scaleLog k L D + 3*ε = (scaleLog k L D + 2*ε)+ε by ring,exp_add _ ε]
  linarith only [ht,mul_le_mul_of_nonneg_left (add_one_le_exp ε)
    (exp_pos (scaleLog k L D + 2*ε)).le]

theorem lower_exp (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    exp (-2*b) ≤ 1-b := by
  have h1 : 0 < 1-b := by linarith
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at h2
  have h3 : (1-b)⁻¹ ≤ 1+2*b := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  rw [← le_log_iff_exp_le h1]
  linarith

theorem lower_scale (hk : 2 ≤ k) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (L D ε : ℝ) :
    exp (scaleLog k L D-2*ε-2*b) ≤ exp (2*(L-ε)-D)*((k:ℝ)/2)*(1-b) := by
  rw [show scaleLog k L D-2*ε-2*b = scaleLog k (L-ε) D + -2*b by unfold scaleLog;ring,
    exp_add,scale_eq hk]
  exact mul_le_mul_of_nonneg_left (lower_exp hb hb') (by positivity)

variable {ι : Type*} [Fintype ι] {l : ι → ℝ}

def multiplier (D : ℝ) (l : ι → ℝ) (i : ι) := exp (2*l i-D)

theorem trace_scale (hk : 2 ≤ Fintype.card ι) (hε : 0 < ε) (hL : cutoff D ε < L)
    (hl : ∀ i, |l i-L| < ε) :
    (4+∑ i, multiplier D l i)/2 ≤ exp (scaleLog (Fintype.card ι) L D + 3*ε) := by
  have hu (i : ι) : multiplier D l i ≤ exp (2*(L+ε)-D) := by
    apply exp_le_exp.mpr
    linarith [(abs_lt.mp (hl i)).2]
  have hh := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  refine le_trans ?_ (absorb_initial hk hε hL)
  rw [show scaleLog (Fintype.card ι) L D + 2*ε =
    scaleLog (Fintype.card ι) (L+ε) D by unfold scaleLog;ring,scale_eq hk]
  linarith only [hh]

end
end Erdos364.ArchRoot
