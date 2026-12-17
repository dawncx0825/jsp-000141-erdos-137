module
public import OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
import all OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
@[expose] public section
/- The error estimate is OpenAI math d8a83e95, Tauberian.Weight.diff_tendsto.
   Here we need the converse passage, from a prime count to a log weight. -/
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT Filter Real Finset
open scoped Topology Classical
noncomputable section

def mass (m : Nat.Primes → ℝ) (x : ℝ) :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val

theorem mass_limit {m : Nat.Primes → ℝ} {C a : ℝ} (h : HasMean m a)
    (hn : ∀ p, 0 ≤ m p) (hb : ∀ p, m p ≤ C) :
    Tendsto (fun x : ℝ => mass m x / x) atTop (𝓝 a) := by
  have w : Tauberian.Weight m C := ⟨hn, hb, (hn ⟨2,Nat.prime_two⟩).trans (hb _)⟩
  have h₁ : Tendsto (fun n : ℕ => mass m n / n) atTop (𝓝 a) := by
    have h₂ := h.sub (w.diff_tendsto.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h₂
    apply h₂.congr'
    filter_upwards with n
    simp only [Function.comp_apply,Tauberian.Weight.diff,Tauberian.theta,mass,Nat.floor_natCast]
    ring
  have h₂ := (h₁.comp (tendsto_nat_floor_atTop (α:=ℝ))).mul
    (tendsto_nat_floor_div_atTop (R:=ℝ))
  rw [mul_one] at h₂
  apply h₂.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hpos : (⌊x⌋₊:ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.mpr hx).ne'
  simp only [Function.comp_apply,mass,Nat.floor_natCast]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hpos]

theorem mass_scale {m : Nat.Primes → ℝ} {a b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun x : ℝ => mass m x / x) atTop (𝓝 a)) :
    Tendsto (fun s : ℝ => mass m (s*b) / s) atTop (𝓝 (a*b)) := by
  have ht := (h.comp (tendsto_id.atTop_mul_const hb)).mul_const b
  apply ht.congr'
  filter_upwards with s
  simp only [Function.comp_apply,id_eq,div_mul_eq_div_div, div_mul_cancel₀ _ hb.ne']

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.mass_limit
#print axioms Erdos137.PrimeSplit.mass_scale
