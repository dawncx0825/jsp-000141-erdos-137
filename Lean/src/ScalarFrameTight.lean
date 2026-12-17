import ScalarFrameActiveRead

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section

def margin (e : ℝ) (d : ℕ) := (1-e)^d * (1/(2:ℝ)^d)
def tight (e : ℝ) (d : ℕ) (B D : Band) :=
  margin e d * B.lo ≤ D.lo ∧ (1-e)^d * D.hi ≤ 1/(2:ℝ)^d * B.hi

theorem tight_root (e : ℝ) (B : Band) : tight e 0 B B := by simp [tight,margin]

theorem tight_step {e : ℝ} {B D : Band} {d : ℕ} (h : tight e d B D)
    (a : Angle) (he : a.η ≤ e) (hs : e < 1) : tight e (d+1) B (a.leaf D) := by
  have hp : 0 < 1-e := sub_pos.mpr hs
  constructor
  · calc
      _ = (1-e)/2 * (margin e d * B.lo) := by unfold margin; rw [pow_succ,pow_succ]; ring
      _ ≤ (1-e)/2 * D.lo := mul_le_mul_of_nonneg_left h.1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) D.pos.le
  calc
    _ = ((1-e)*(1+a.η)) / 2 * ((1-e)^d * D.hi) := by rw [pow_succ,Angle.leaf_hi]; ring
    _ ≤ 1/2 * ((1-e)^d * D.hi) := by
      have hv : (1-e)*(1+a.η) ≤ (1-e)*(1+e) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      have hh := D.hi_pos
      exact mul_le_mul_of_nonneg_right (by nlinarith [_root_.sq_nonneg e]) (by positivity)
    _ ≤ 1/2 * (1/(2:ℝ)^d * B.hi) := mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem tight_fit {e κ w : ℝ} (hk : 0 < κ) (hw : 0 < w) (p : Padding)
    {B D : Band} {d : ℕ} (h : tight e d (B.scale κ hk) D) (hc : w = 1/(2:ℝ)^d)
    (hz : p.z ≤ (1-e)^d) :
    p.z * (B.scale (w*κ) (mul_pos hw hk)).lo ≤ D.lo ∧
    D.hi ≤ (B.scale (w*κ) (mul_pos hw hk)).hi / p.z := by
  rw [Band.lo_scale,Band.hi_scale,hc]
  constructor
  · refine le_trans ?_ h.1
    rw [Band.lo_scale,margin]
    have hh := B.pos
    grw [hz]
    exact le_of_eq (by ring)
  rw [le_div_iff₀ p.pos,mul_comm D.hi]
  refine (mul_le_mul_of_nonneg_right hz D.hi_pos.le).trans (h.2.trans_eq ?_)
  rw [Band.hi_scale]; ring

end
end Erdos137.Scalar.Frame.Cold
