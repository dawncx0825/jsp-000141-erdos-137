import ScalarFrameShadowCanvas
import UpCalendar

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal Cone Finset Erdos137.Up Erdos137.Scalar.Sink
open scoped Classical BigOperators
noncomputable section
variable {P : Type} {D d s : ℕ} {w : P → ℝ} {T U : Finset P}


open Real Filter Calendar

def bend (G b : ℕ) := 1 - exp (-eps G / ((b:ℝ)+1))

theorem bend_bounds (G b : ℕ) : eps G/(2*((b:ℝ)+1)) ≤ bend G b ∧ bend G b ≤ eps G := by
  have hp := eps_pos G
  have hp' : eps G ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (_root_.sq_nonneg _))
  let u := eps G / ((b:ℝ)+1)
  have hu : 0 < u := by unfold u;positivity
  have hh : u ≤ eps G := div_le_self hp.le (by simp)
  have h : bend G b = 1-exp (-u) := by simp [bend,u,neg_div]
  have hv : exp (-u)*(u+1) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_left (add_one_le_exp u) (exp_pos (-u)).le
  have hl : exp (-u) ≤ 1-u/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < u+1)
    exact hv.trans (by nlinarith)
  rw [h,show eps G / (2*((b:ℝ)+1)) = u/2 by unfold u;field_simp]
  constructor <;> linarith [add_one_le_exp (-u)]

theorem narrow_bend (b D : ℕ) : ∀ᶠ G in atTop, Narrow (bend G b) D := by
  have h₀ := eps_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have hh := (eps_zero.const_mul (((D:ℝ)+1)^2)).eventually
    (ge_mem_nhds (by norm_num : ((D:ℝ)+1)^2*0 < 1/8))
  filter_upwards [h₀,hh] with G hg hG
  obtain ⟨hl,hu⟩ := bend_bounds G b
  have := eps_pos G
  exact ⟨lt_of_lt_of_le (by positivity) hl,hu.trans hg,
    (mul_le_mul_of_nonneg_left hu (_root_.sq_nonneg _)).trans hG⟩

theorem dyadicCap (P : Type) [Fintype P] {Z : ℕ} (hz : Z+1=2^d)
    (l : Leaves P Z) (m : ℕ) (hm : portion l = 1/(2:ℝ)^m) : m ≤ maxDepth P Z d := by
  have he : (Z:ℝ)+1=2^d := by exact_mod_cast hz
  have hi := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  cases l with
  | inl i =>
    have hw : d = m := hi (by simpa [portion,he] using hm)
    unfold maxDepth
    omega
  | inr i =>
    suffices maxDepth P Z d = m by omega
    exact hi (by apply inv_injective; simpa [portion,he,maxDepth,smallLeaves,pow_add] using hm)

end
end Erdos137.Scalar.Frame.Cold.Shadow
