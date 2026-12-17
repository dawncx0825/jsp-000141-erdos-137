import GeomCascadeDefect
import OAI.NumberTheory.Beal.Bose

/- The endpoint error is at most 4 n B u uniformly in the alphabet.
   Taking u = 2B/S makes the bound 8 n B²/S. Only the integrable
   correction is passed through the large-alphabet limit. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Finset Real
open scoped Topology

variable {l δ : ℕ → ℝ} {n : ℕ} {u B : ℝ}

def correction (l δ : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  ∑ j ∈ range n, change (l j) (δ j) r

theorem change_eq (l δ : ℝ) :
    change l δ = (Ioi l).indicator (fun x => δ * x⁻¹) := by
  ext x
  simp [change, Set.indicator, div_eq_mul_inv]

theorem int_change {l : ℝ} (hl : 0 < l) (δ : ℝ) : Integrable (change l δ) logHaar := by
  rw [change_eq, integrable_indicator_iff measurableSet_Ioi]
  exact (logHaar_integrableOn_Ioi_inv hl).const_mul _

theorem int_correction (hl : ∀ i < n, 0 < l i) (δ : ℕ → ℝ) :
    Integrable (correction l δ n) logHaar :=
  integrable_finsetSum _ fun i hi => int_change (hl i (mem_range.mp hi)) _

theorem integral_correction (hl : ∀ i < n, 0 < l i) (δ : ℕ → ℝ) :
    ∫ r, correction l δ n r ∂logHaar = ∑ i ∈ range n, δ i / l i := by
  unfold correction
  rw [integral_finsetSum _ fun i hi => int_change (hl i (mem_range.mp hi)) _]
  exact sum_congr rfl fun i hi => by
    rw [change_eq, integral_indicator measurableSet_Ioi, integral_const_mul,
      logHaar_integral_Ioi_inv (hl i (mem_range.mp hi)), div_eq_mul_inv]

theorem int_error {l : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (B : ℝ) :
    Integrable (error u l B) logHaar := by
  have hm : logHaar (near u l) ≠ ⊤ := by
    rw [near, logHaar_Icc (by positivity) (by positivity)]
    exact ENNReal.ofReal_ne_top
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hm)

theorem int_budget (hl : ∀ i < n, 0 < l i) (hu : 0 ≤ u) (B : ℝ) :
    Integrable (budget u B l n) logHaar :=
  integrable_finsetSum _ fun i hi => int_error (hl i (mem_range.mp hi)) hu _

theorem integral_error {l : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (hb : 0 ≤ B) :
    ∫ r, error u l B r ∂logHaar ≤ 2 * B * u := by
  have hle : l/(1+u) ≤ l*(1+u) :=
    (div_le_self hl.le (by linarith : 1 ≤ 1+u)).trans (le_mul_of_one_le_right hl.le (by linarith))
  unfold error near
  rw [integral_indicator measurableSet_Icc, setIntegral_const, logHaar_real_Icc (by positivity) hle,
    smul_eq_mul, log_mul hl.ne' (by positivity), log_div hl.ne' (by positivity)]
  have hx := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
    (show 0 < 1 + u by positivity)) hb
  linarith

theorem integral_budget {μ : Measure ℝ} (hμ : μ ≤ logHaar) (hl : ∀ i < n, 0 < l i)
    (hu : 0 ≤ u) (hb : 0 ≤ B) :
    ∫ r, budget u B l n r ∂μ ≤ n * (2 * B * u) := by
  refine (integral_mono_measure hμ (Eventually.of_forall fun r =>
    budget_nonneg hb u l n r) (int_budget hl hu B)).trans ?_
  unfold budget
  rw [integral_finsetSum _ fun i hi => int_error (hl i (mem_range.mp hi)) hu B, ← nsmul_eq_mul]
  simpa using sum_le_card_nsmul (range n)
    (fun i => ∫ r, error u (l i) B r ∂logHaar) (2 * B * u)
      (fun i hi => integral_error (hl i (mem_range.mp hi)) hu hb)

theorem integral_defect {μ : Measure ℝ} (hμ : μ ≤ logHaar) (hl : ∀ i < n, 0 < l i)
    (hu : 0 ≤ u) (hb : 0 ≤ B)
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ∀ᵐ r ∂μ, f r + correction l δ n r ≤ g r + 2*budget u B l n r) :
    (∫ r, f r ∂μ) - (∫ r, g r ∂μ) ≤ 4*n*B*u - ∫ r, correction l δ n r ∂μ := by
  have hc := (int_correction hl δ).mono_measure hμ
  have he := (int_budget hl hu B).mono_measure hμ
  have h := integral_mono_ae (hf.add hc) (hg.add (he.const_mul 2)) hd
  simp only [Pi.add_apply] at h
  rw [integral_add hf hc, integral_add hg (he.const_mul 2), integral_const_mul] at h
  linarith only [h, integral_budget hμ hl hu hb]

theorem zoom_defect [Bose] {K : Type} [Field K] [CharZero K] {p : Nat.Primes}
    {J : Type} {F : Filter J} {b : J → ℝ}
    (L : J → LocalModel K p) (I : Cone.Sector) (ht : Tendsto b F atTop)
    (hl : ∀ i < n, 0 < l i) (hu : 0 ≤ u) (hb : 0 ≤ B)
    {f g : J → ℝ → ℝ} (hf : ∀ᶠ j in F, Integrable (f j) ((L j).μ I (b j)))
    (hg : ∀ᶠ j in F, Integrable (g j) ((L j).μ I (b j)))
    (hd : ∀ᶠ j in F, ∀ᵐ r ∂(L j).μ I (b j),
      f j r + correction l δ n r ≤ g j r + 2*budget u B l n r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in F, (∫ r, f j r ∂(L j).μ I (b j)) - (∫ r, g j r ∂(L j).μ I (b j)) ≤
      4*n*B*u - I.mass * (∑ i ∈ range n, δ i / l i) + η := by
  have hc := Bose.tends_μ L I ht (int_correction hl δ)
  rw [integral_correction hl] at hc
  filter_upwards [hf, hg, hd, hc.eventually (Ioi_mem_nhds (sub_lt_self _ hη))] with j h1 h2 h3 h4
  refine (integral_defect ((L j).bose.μ_le_logHaar I (b j)) hl hu hb h1 h2 h3).trans ?_
  change I.mass * (∑ i ∈ range n, δ i / l i) - η < ∫ r, correction l δ n r ∂(L j).μ I (b j) at h4
  linarith only [h4]

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.zoom_defect
