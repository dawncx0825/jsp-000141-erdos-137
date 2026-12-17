import ScalarFrameCarrySphere
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
open OAI.NumberTheory.Beal.Width Real
variable {p d m k : ℕ} {B L ε ε₀ ρ u C : ℝ}

def unitWidth (n d p : ℕ) : ℝ := (d:ℝ)/n*log p

theorem adjust (hk : 0 < k) (hkn : k < n) (hd : d ≤ n) (hp : 0 < p)
    (hε : 0 < ε₀)
    (hδ : (k:ℝ)*log p ≤ ε₀*((n:ℝ)-k)) :
    let b := n/k*k
    0 < n/k ∧ b ≤ n ∧ 0 < b ∧ unitWidth n d p ≤ unitWidth b d p ∧
      unitWidth b d p ≤ unitWidth n d p + ε₀ ∧
      exp (unitWidth b d p)^b = (p:ℝ)^d := by
  let b := n/k*k
  have h₁ := Nat.div_pos hkn.le hk
  have h₂ : b ≤ n := Nat.div_mul_le_self n k
  have h₃ : 0 < b := Nat.mul_pos h₁ hk
  have h₄ : n < b+k := by
    have ht := Nat.mod_add_div n k
    rw [mul_comm k] at ht
    have := Nat.mod_lt n hk
    unfold b
    omega
  have h₅ : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) hkn
  have h₆ : (0:ℝ) < b := by exact_mod_cast h₃
  have h₇ : (b:ℝ) ≤ n := by exact_mod_cast h₂
  have h₈ : (n:ℝ) < b+k := by exact_mod_cast h₄
  have h₉ : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp))
  refine ⟨h₁,h₂,h₃,mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) h₆ h₇) h₉,?_,?_⟩
  · change unitWidth b d p ≤ _
    have hda : (d:ℝ) ≤ n := by exact_mod_cast hd
    have ha : ((d:ℝ)/n)*(n-b)*log p ≤ (k:ℝ)*log p := by
      apply mul_le_mul_of_nonneg_right _ h₉
      exact (mul_le_of_le_one_left (sub_nonneg.mpr h₇)
        ((div_le_one h₅).mpr hda)).trans (by linarith)
    have hb : ε₀*((n:ℝ)-k) ≤ ε₀*b := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [unitWidth,unitWidth,div_mul_eq_mul_div,div_le_iff₀ h₆]
    have hdn : ((d:ℝ)/n)*n = d := div_mul_cancel₀ _ h₅.ne'
    have hz : ((d:ℝ)/n)*n*log p = d*log p := by rw [hdn]
    linarith only [ha,hδ,hb,hz]
  · change exp (unitWidth b d p)^b = _
    rw [unitWidth,← Real.exp_nat_mul,show (b:ℝ)*((d:ℝ)/b*log p) = d*log p by
      field_simp,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]

theorem abundance (h : 0 < ε₀) : ∃ L : ℝ, 2 < L ∧ 1+3*L⁻¹ ≤ exp ε₀ ^ 2 := by
  have h₁ : 1 < exp ε₀ ^ 2 := one_lt_pow₀ (Real.one_lt_exp_iff.mpr h) two_ne_zero
  obtain ⟨L,hL⟩ := exists_gt (max 2 (3/(exp ε₀ ^ 2 - 1)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hL
  have hp : 0 < L := by linarith
  rw [div_lt_iff₀ (by linarith)] at hb
  refine ⟨L,ha,?_⟩
  rw [← div_eq_mul_inv,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith

theorem survives_bound (hc : 0 < C) (hu : log (2*C)+ε₀ < ρ)
    (hl : u ≤ ρ + ε₀) (he : 2*(Module.finrank ℚ K:ℝ)*ρ ≤ log p)
    (hp : p.Prime) :
    (2*(C*exp u))^Module.finrank ℚ K < (p:ℝ) := by
  have hx : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_lt_log_iff (by positivity) hx,Real.log_pow,← mul_assoc,
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp]
  have hp' : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  linarith only [mul_lt_mul_of_pos_left (show log (2*C)+u < 2*ρ by linarith) hp',he]

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
