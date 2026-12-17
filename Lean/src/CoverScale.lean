import CoverEmbedding

namespace Erdos364.CoverField
open NumberField OAI.NumberTheory.Beal.Jets Stability Real
noncomputable section

variable {p : Nat.Primes} {n : ℕ} {E : Type} [Field E] [NumberField E]

def localC (n : ℕ) (p : Nat.Primes) :=
  if p.val ∣ n then cp p.val (n.factorization p.val) * log p.val else 0

def localD (n : ℕ) (p : Nat.Primes) :=
  if p.val ∣ n then dp p.val (n.factorization p.val) * log p.val
  else if p.val = 3 then -(log p.val/2) else 0

def localW (n : ℕ) (p : Nat.Primes) :=
  if p.val ∣ n then wt p.val (n.factorization p.val) * log p.val else 0

theorem localC_nonneg (h : Triple n) (p : Nat.Primes) : 0 ≤ localC n p := by
  unfold localC
  split
  · rename_i hd
    have hn : n ≠ 0 := by have := h.big; omega
    have hm := (p.prop.pow_dvd_iff_le_factorization hn).mp (powerful_iff.mp h.mid _ p.prop hd)
    exact mul_nonneg (active_ratios p.val _ hm).1.le
      (log_nonneg (by exact_mod_cast p.prop.one_lt.le))
  · exact le_rfl

theorem localW_eq (hpn : p.val ∈ n.primeFactors) (σ : E →+* ℂ_[p]) :
    weight n (atPlace σ) = (atDegree σ : ℝ)/degree E * localW n p := by
  rw [weight_eq hpn (atPlace_above σ),ell_atPlace,localW,
    ite_eq_left (Nat.mem_primeFactors.mp hpn).2.1]
  ring

theorem c_scale (hn : n ≠ 0) (hd : p.val ∣ n) (σ : E →+* ℂ_[p]) :
    ‖(n:ℂ_[p])/6‖ = exp (-localC n p) := by
  have hn0 : (n:ℂ_[p]) ≠ 0 := by exact_mod_cast hn
  have h6 : (6:ℂ_[p]) ≠ 0 := by norm_num
  have hmass := mass_eq p.prop (atPlace_above σ) hn
  rw [ell_atPlace,mass,atPlace_eq,atPlace_eq,map_ofNat,map_natCast,log_pow,log_pow] at hmass
  rw [← exp_log (norm_pos_iff.mpr (div_ne_zero hn0 h6)),norm_div,
    log_div (norm_ne_zero_iff.mpr hn0) (norm_ne_zero_iff.mpr h6),localC,ite_eq_left hd]
  apply congrArg exp
  have ht : (atDegree σ : ℝ)/degree E ≠ 0 := by
    exact (div_pos (by exact_mod_cast atDegree_pos σ) deg_pos).ne'
  apply mul_left_cancel₀ ht
  linear_combination -hmass

theorem log_half {r : ℂ_[p]} (hr : r^2 = 3) (hp : p.val = 3) :
    log ‖r‖ = -(log p.val/2) := by
  have h : r^2 = (p.val:ℂ_[p]) := by rw [hr]; exact_mod_cast hp.symm
  have ht := congrArg (fun x => log ‖x‖) h
  simp only [norm_pow,log_pow,norm_prime,log_inv] at ht
  push_cast at ht
  linarith

theorem d_scale {r : ℂ_[p]} (hr : r^2 = 3) (hd : p.val ∣ n) :
    exp (-localD n p) * Jet.loss r p.val = exp (-localC n p) := by
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have hp0 : (p.val:ℂ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hl : 0 < Jet.loss r p.val := by
    unfold Jet.loss
    split_ifs <;> positivity
  rw [← exp_log hl,← exp_add]
  apply congrArg exp
  rw [localD,localC,ite_eq_left hd,ite_eq_left hd]
  unfold Jet.loss dp cp
  by_cases h2 : p.val = 2
  · simp only [h2,show (2:ℕ) ≠ 3 by decide,ite_true,ite_false,true_or,log_one]
    ring
  by_cases h3 : p.val = 3
  · rw [ite_eq_right h2,ite_eq_left h3,ite_eq_left h3,ite_eq_left (Or.inr h3),log_half hr h3]
    ring
  rw [ite_eq_right h2,ite_eq_right h3,ite_eq_right h3,ite_eq_right (not_or.mpr ⟨h2,h3⟩),norm_prime,log_inv]
  ring

theorem inactive_scale {r : ℂ_[p]} (hr : r^2 = 3) (hd : ¬p.val ∣ n) :
    exp (-localD n p) * (if p.val = 3 then ‖r‖ else 1) = 1 := by
  rw [localD,ite_eq_right hd]
  split
  · rename_i hp
    have hr0 : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
    rw [← log_half hr hp,exp_neg,exp_log (norm_pos_iff.mpr hr0),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]
  · simp

end
end Erdos364.CoverField
