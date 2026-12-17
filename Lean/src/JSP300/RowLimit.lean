import JSP300.PointHeight
import JSP300.FrameError

namespace Erdos364.Stability
open NumberField Real Finset Score ArchRoot
open scoped Classical
noncomputable section
variable {E : Type*} [Field E] [NumberField E] {n k : ℕ} {r q : E}

def totalWeight (E : Type*) [Field E] [NumberField E] (n : ℕ) (hn : 1 < n) :=
  ∑ v ∈ active E n hn, weight n v

def charge (n : ℕ) (hn : 1 < n) (S : FinitePlace E → ℝ) :=
  ∑ v ∈ active E n hn, weight n v*(2*S v-log 2)

lemma charge_le (h : Triple n) (S : FinitePlace E → ℝ) {t : ℝ}
    (hs : ∀ v ∈ active E n h.big, S v ≤ log 2/2 + t) :
    charge n h.big S ≤ 2*t*totalWeight E n h.big := by
  rw [charge,totalWeight,mul_sum]
  apply sum_le_sum
  intro v hv
  have hw := (mass_pos h hv).le.trans (stable_weight h hv).1
  rw [mul_comm (2*t)]
  exact mul_le_mul_of_nonneg_left (by linarith [hs v hv]) hw

/-- The specialization of the finite-place upper inequality, after the
local integrals are evaluated but before any limiting argument. -/
def RowInequality (h : Triple n) (q : E) (j : E → ℝ) (S : E → FinitePlace E → ℝ) :=
  ∀ a : E, a ≠ 0 → IsIntegral ℤ a → IsIntegral ℤ (a*q) →
  ∀ s : Finset (FinitePlace E), (∀ v, delta v a (a*q) ≠ 0 → v ∈ s) →
  earnings E n + 2*(7/√3)*(∑ v ∈ s, delta v a (a*q)/degree E) - charge n h.big (S a) ≤
    (7/√3)*(j a + log 8 + 4*log 8/degree E + log 12 + 4*theta)

def MetricEstimate (h : Triple n) (k : ℕ) (r q : E)
    (j : E → ℝ) (S : E → FinitePlace E → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ (a : E) (L : ℝ), a ≠ 0 → B < L →
    (∀ v : InfinitePlace E, |rowLog n r q a v-L| < ε) →
    j a ≤ 2*L - 4*log 8/degree E + log ((k:ℝ)/2) + 3*ε ∧
    ∀ v ∈ active E n h.big, S a v ≤ log 2/2 + (allowance n k + 3*ε)

lemma row_support (hr : r^2=3) (hu : form r q ≠ 0) (hint : IsIntegral ℤ (form r q)⁻¹)
    {a : E} (ha : a ≠ 0) (v : FinitePlace E) (hv : delta v a (a*q) ≠ 0) :
    v ∈ places a ha ∪ places (form r q) hu := by
  by_contra h
  rw [mem_union,mem_places,mem_places] at h
  push Not at h
  simp [row_delta v hr hu hint ha,h.1,h.2] at hv

theorem row_limit (h : Triple n) (hr : r^2=3) (hu : form r q ≠ 0)
    (hint : IsIntegral ℤ (form r q)⁻¹) {j : E → ℝ} {S : E → FinitePlace E → ℝ}
    (ineq : RowInequality h q j S) (metric : MetricEstimate h k r q j S) :
    total n ≤ (7/√3)*(2*splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 + 4*theta)
      + 2*allowance n k*totalWeight E n h.big := by
  have hw : 0 ≤ totalWeight E n h.big :=
    sum_nonneg fun v hv => (mass_pos h hv).le.trans (stable_weight h hv).1
  have hc : 0 < 5*(7/√3)+6*totalWeight E n h.big := by positivity
  apply le_of_forall_sub_le
  intro d hd
  let ε := d/(5*(7/√3)+6*totalWeight E n h.big)
  have hε : 0 < ε := div_pos hd hc
  obtain ⟨B,hB⟩ := metric ε hε
  obtain ⟨a,L,ha,ha1,ha2,hL,hbal,hfin⟩ := balanced_row n hr hu hint hε B
  obtain ⟨hj,hs⟩ := hB a L ha hL hbal
  have hfee := charge_le h (S a) hs
  let s := places a ha ∪ places (form r q) hu
  have ht := ineq a ha ha1 ha2 s (row_support hr hu hint ha)
  rw [earnings_eq E h] at ht
  have hR : 0 ≤ (7:ℝ)/√3 := by positivity
  have hd' : ε*(5*(7/√3)+6*totalWeight E n h.big) = d := div_mul_cancel₀ _ hc.ne'
  linarith only [ht,hfee,hd',mul_le_mul_of_nonneg_left hj hR,
    mul_le_mul_of_nonneg_left (hfin s subset_union_left subset_union_right) hR]

end
end Erdos364.Stability
