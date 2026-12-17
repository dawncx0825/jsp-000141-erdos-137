import JSP300.PrimeSupport
import JSP300.StabilityGain
import JSP300.StabilityInactive
import JSP300.StabilityLines

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {p n : ℕ} {v : FinitePlace K}

def weight (n : ℕ) (v : FinitePlace K) := factor (ratio n v) * mass n v

theorem weight_eq (hpn : p ∈ n.primeFactors) (hv : v ∈ above K p) :
    weight n v = wt p (n.factorization p)*ell v p := by
  obtain ⟨hp,_,hn⟩ := Nat.mem_primeFactors.mp hpn
  rw [weight,ratio_at hpn hv,mass_eq hp hv hn,wt,mul_assoc]

/-- The inactive loss at 3 is the only nonzero inactive term charged
to a powerful step-one triple. -/
def contribution (n p : ℕ) (v : FinitePlace K) : ℝ :=
  if p ∣ n then
    psi (mass n v) (dp p (n.factorization p)*ell v p) (weight n v) - weight n v*log 2
  else psi 0 (-(ell v p/2)) 0

theorem contribution_eq (h : Triple n) (hs : p ∈ support n) (hv : v ∈ above K p) :
    contribution n p v = localGain p (n.factorization p)*ell v p := by
  obtain ⟨hp,hm⟩ := support_cases h hs
  have hl := ell_pos hp hv
  unfold contribution
  split
  · rename_i hd
    have hn : n ≠ 0 := by have := h.big; omega
    have hpn := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
    rw [mass_eq hp hv hn,weight_eq hpn hv]
    exact local_score p _ ((hp.pow_dvd_iff_le_factorization hn).mp
      (powerful_iff.mp h.mid p hp hd)) _ hl
  · rename_i hd
    have he : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
    have hp3 : p = 3 := (hm.resolve_left (by omega)).1
    rw [he,hp3]
    exact inactive_three _ (by rw [← hp3]; exact hl.le)

def earnings (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ p ∈ support n, ∑ v ∈ above K p, contribution n p v

theorem earnings_eq (K : Type*) [Field K] [NumberField K] (h : Triple n) :
    earnings K n = total n := by
  rw [total_places K h]
  exact sum_congr rfl fun _ hp => sum_congr rfl fun _ hv => contribution_eq h hp hv

theorem stable_weight (h : Triple n) (hv : v ∈ active K n h.big) :
    mass n v ≤ weight n v ∧ weight n v ≤ 2/√3*mass n v := by
  have hm := (mass_pos h hv).le
  obtain ⟨h1,h2⟩ := ratio_range h hv
  obtain ⟨ht,ht'⟩ := factor_range h1 h2
  exact ⟨le_mul_of_one_le_left hm ht, mul_le_mul_of_nonneg_right ht' hm⟩

end
end Erdos364.Stability
