import GeomMuxWeights
import GeomCascadeColumn

/- The OAI residual curve agrees with the cascade baseline, even
   when a large first jump is split into consecutive empty edges
   with a common effective frequency. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Sensor Finset Cascade
open scoped Classical BigOperators
variable {N n : ℕ} (c : Curve N) {r : ℝ}

theorem resid_nonneg : 0 ≤ c.resid r :=
  sub_nonneg.mpr (min_le_left ..)

theorem resid_ge (j : Fin (N+1)) :
    c.H - c.level j - (c.Q + c.slope j)/r ≤ c.resid r := by
  have hl : c.lid r ≤ c.line j r := inf'_le _ (mem_univ j)
  unfold Curve.resid Curve.cap
  refine le_trans ?_ (sub_le_sub (le_max_right (0:ℝ) (c.H - c.Q/r))
    ((min_le_right (c.full r) _).trans hl))
  unfold Curve.line
  rw [add_div]
  exact le_of_eq (by ring)

/-- A prefix ending at a real node has λ=1. The previous empty nodes
    can have any λ in [0,1]. -/
theorem baseline_le (h d : ℕ → ℝ)
    (hp : ∀ i < n, ∃ (j : Fin (N+1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      c.H - h i = t * (c.H - c.level j) ∧
      (∑ k ∈ range (i+1), d k) = t * (c.Q + c.slope j)) :
    baseline c.H h d n r ≤ c.resid r := by
  induction n with
  | zero => exact resid_nonneg c
  | succ m ih =>
    obtain ⟨j,t,h0,h1,hg,hd⟩ := hp m (by omega)
    rw [baseline]
    refine max_le (ih fun i hi => hp i (by omega)) (max_le (resid_nonneg c) ?_)
    rw [hg,hd,mul_div_assoc,← mul_sub]
    exact (mul_le_mul_of_nonneg_left (resid_ge c j) h0).trans
      (mul_le_of_le_one_left (resid_nonneg c) h1)

theorem baseline_ge (h d : ℕ → ℝ) (hc : c.Valid) (hr : 0 < r)
    (hp : ∀ j : Fin (N+1), ∃ i < n, h i = c.level j ∧
      (∑ k ∈ range (i+1), d k) = c.Q + c.slope j) :
    c.resid r ≤ baseline c.H h d n r := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => c.line j r)
  obtain ⟨i,hi,hh,hs⟩ := hp j
  have hb := baseline_prefix c.H h d hi r
  rw [hh,hs,add_div] at hb
  have hl : 0 ≤ c.line j r := add_nonneg (hc.level _) (div_nonneg (hc.slope _) hr.le)
  have hn : 0 ≤ baseline c.H h d n r := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (le_max_left ..).trans (le_max_right ..)
  unfold Curve.resid Curve.cap Curve.lid
  rw [hj]
  change max 0 (c.H - c.Q / r) - min (max 0 (c.H - c.Q / r)) (c.line j r) ≤ _
  rcases le_total (max 0 (c.H - c.Q / r)) (c.line j r) with hs|hs
  · rw [min_eq_left hs,sub_self]
    exact hn
  rw [min_eq_right hs,sub_le_iff_le_add]
  refine max_le (add_nonneg hn hl) ?_
  unfold Curve.line
  linarith only [hb]

theorem score_prefix (d : ℕ → ℝ)
    (hd : ∀ j : Fin (N+1), d j.val = increment (fun i => c.Q + c.slope i) j)
    (j : Fin (N+1)) :
    (∑ i ∈ range (j.val+1), d i) = c.Q + c.slope j := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero,sum_range_succ,sum_range_zero,zero_add]
    simpa [increment] using hd 0
  | succ j ih =>
    rw [sum_range_succ,hd j.succ,Fin.val_succ,← Fin.val_castSucc j,ih]
    simp [increment]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.baseline_le
#print axioms Erdos137.Relative.Multiplex.baseline_ge
#print axioms Erdos137.Relative.Multiplex.score_prefix

end

/- The initial edge has the exact OAI score, including the term
   linear in T. Its effective frequency is displaced by O(1/T).
   We bound the reciprocal error used in the logarithmic toll. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Sensor Finset Filter
open scoped Classical BigOperators

def lead (l c T h : ℝ) := (T^2 + T*c)*l/(T^2-h)

theorem lead_bounds {l c q T B h : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hq : 0 < q) (ht : 0 < T)
    (hh : 0 ≤ h) (hh' : h ≤ B*T) (hB : B < T)
    (hgap : B+q*c < (1-q)*T) :
    l ≤ lead l c T h ∧ lead l c T h < l/q ∧
    (T^2-h)*lead l c T h = (T^2+T*c)*l ∧
    1/l - 1/lead l c T h ≤ (B+c)/(T*l) := by
  have h1 : 0 < T^2-h := by nlinarith only [hh',mul_lt_mul_of_pos_right hB ht]
  have h2 : 0 < T^2 + T*c := by positivity
  have h3 : 0 ≤ B := nonneg_of_mul_nonneg_left (hh.trans hh') ht
  unfold lead
  refine ⟨(le_div_iff₀ h1).mpr ?_,(div_lt_div_iff₀ h1 hq).mpr ?_,
    mul_div_cancel₀ _ h1.ne',?_⟩
  · nlinarith only [mul_nonneg hl.le (add_nonneg hh (mul_pos ht hc).le)]
  · rw [mul_right_comm, mul_comm l]
    refine mul_lt_mul_of_pos_right ?_ hl
    nlinarith only [mul_lt_mul_of_pos_right hgap ht,hh']
  · rw [one_div_div]
    have hx : 1/l - (T^2 - h)/((T^2+T*c)*l) = (T*c+h)/((T^2+T*c)*l) := by
      field_simp
      ring
    rw [hx]
    have hy : 0 ≤ (B+c) * (T*c) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    nlinarith only [hy,mul_le_mul_of_nonneg_right hh' ht.le]

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

theorem eventual_head (i : D) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    let l := (P.base i).lo
    let q := ratio (P.base i)
    let c := 1/(1-q)
    ∀ᶠ T in atTop,
      let h := s*T+a
      l ≤ lead l c T h ∧ lead l c T h < l/q ∧
      (T^2-h)*lead l c T h = edgeScore P 1 T 0 i (0,none) ∧
      1/l - 1/lead l c T h ≤ (s+|a|+c)/(T*l) := by
  let q := ratio (P.base i)
  let c := 1/(1-q)
  have hq : 0 < 1-q := sub_pos.mpr (ratio_lt _)
  have hc : 0 < c := one_div_pos.mpr hq
  filter_upwards [eventually_gt_atTop (s+|a|),eventually_gt_atTop ((s+|a|+q*c)/(1-q)),
    eventually_gt_atTop (|a|/s),eventually_gt_atTop 1] with T hT hqT hsT h1
  have h0 : 0 < T := zero_lt_one.trans h1
  have hlow : 0 ≤ s*T+a := by linarith only [(div_lt_iff₀ hs).mp hsT,neg_le_abs a]
  have hhigh : s*T+a ≤ (s+|a|)*T := by
    nlinarith only [le_abs_self a,mul_le_mul_of_nonneg_right h1.le (abs_nonneg a)]
  have he := lead_bounds (P.base i).pos hc (ratio_pos (P.base i)) h0 hlow hhigh hT
    (by rw [mul_comm (1-q)]; exact (div_lt_iff₀ hq).mp hqT)
  refine ⟨he.1,he.2.1,he.2.2.1.trans ?_,he.2.2.2⟩
  rw [first]
  simp only [Mux.height,one_mul,Pi.zero_apply,add_zero,c,q,mul_one_div]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.eventual_head
