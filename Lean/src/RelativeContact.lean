import RelativePrism
import RelativeDisc
import JSP300.RelativeJet

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Finset OAI.NumberTheory.Beal.Jets Real

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {r : 𝓞 F}

omit [NumberField F] in
lemma root_map (hr : r^2 = 3) (φ : F →+* ℂ_[p]) : φ r ^ 2 = 3 := by
  change φ (algebraMap (𝓞 F) F r) ^ 2 = 3
  rw [← map_pow, ← map_pow, hr,map_ofNat,map_ofNat]

lemma partner (hF : finrank ℚ F = 2) (φ : F →+* ℂ_[p]) :
    ∃ ψ, φ ≠ ψ ∧ ∀ σ, σ = φ ∨ σ = ψ := by
  classical
  have hcard : (univ : Finset (F →+* ℂ_[p])).card = 2 := by
    rw [card_univ, Embeddings.card,hF]
  obtain ⟨σ,τ,hne,heq⟩ := card_eq_two.mp hcard
  have hall (ρ : F →+* ℂ_[p]) : ρ = σ ∨ ρ = τ := by
    simpa only [heq, mem_insert,mem_singleton] using mem_univ ρ
  rcases hall φ with rfl|rfl
  · exact ⟨τ,hne,hall⟩
  · exact ⟨σ,hne.symm,fun ρ => (hall ρ).symm⟩

variable {φ ψ : F →+* ℂ_[p]} (P : Prism p F) (m : ℕ)

lemma opposite_root (hr : r^2 = 3) (hF : finrank ℚ F = 2) (hne : φ ≠ ψ)
    (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    ψ r = -φ r := by
  classical
  have heq : (univ : Finset (F →+* ℂ_[p])) = {φ,ψ} := by
    ext σ
    simp [hpair σ]
  have hs : (Algebra.trace ℤ (𝓞 F) r : ℂ_[p]) = φ r + ψ r := by
    rw [← Rat.cast_intCast, Algebra.coe_trace_int,← eq_ratCast (algebraMap ℚ ℂ_[p]),
      trace_eq_sum_embeddings ℂ_[p]]
    rw [← Equiv.sum_comp (RingHom.equivRatAlgHom F ℂ_[p]), heq, sum_pair hne]
    rfl
  rw [root_trace hr hF,Int.cast_zero] at hs
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs.symm)

lemma contact_lower (hr : r^2 = 3) (hF : finrank ℚ F = 2) (hne : φ ≠ ψ)
    (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    ‖2*φ r‖ ≤ ‖P.ev (m,φ) (P.eta (m,ψ))‖ := by
  have hu : ‖ψ r‖ ≤ 1 := Jet.root_integral (root_map hr ψ)
  let x := P.of r - P.teich m (ψ r)
  have hv (σ : F →+* ℂ_[p]) : P.ev (m,σ) x = σ r - ψ r := by
    rw [show x = _ from rfl,map_sub,P.ev_of,P.ev_teich _ _ _ hu]
  have hd := (P.ker (m,ψ) x).mp ((hv ψ).trans (sub_self _))
  obtain ⟨y,hy⟩ := hd
  have he := hv φ
  rw [hy,map_mul,opposite_root hr hF hne hpair,sub_neg_eq_add,← two_mul] at he
  rw [← he,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

lemma contact_upper (hr : r^2 = 3) (hF : finrank ℚ F = 2) (hne : φ ≠ ψ)
    (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    ‖P.ev (m,φ) (P.eta (m,ψ))‖ ≤ ‖2*φ r‖ := by
  classical
  let idx := fun ρ => if ρ = φ then (1:ℕ) else 0
  have hinj : Function.Injective idx := by
    intro σ τ heq
    rcases hpair σ with rfl|rfl <;> rcases hpair τ with rfl|rfl <;> simp_all [idx]
  let : LinearOrder (F →+* ℂ_[p]) := LinearOrder.lift' idx hinj
  have hlt : ψ < φ := by change idx ψ < idx φ; simp [idx,hne.symm]
  have heq : (univ : Finset (F →+* ℂ_[p])) = {φ,ψ} := by
    ext σ
    simp [hpair σ]
  have hh := P.contact_discr m
  have ht : ∀ f : (F →+* ℂ_[p]) → (F →+* ℂ_[p]) → ℝ,
      (∑ σ, ∑ τ with τ < σ, f σ τ) = f φ ψ := by
    intro f
    simp only [heq,sum_filter,sum_pair hne]
    simp [hlt,not_lt_of_ge hlt.le]
  have hc : ‖(12 : ℂ_[p])‖ = ‖2*φ r‖^2 := by
    rw [← norm_pow,mul_pow,root_map hr]; norm_num
  have hn : 0 < ‖2*φ r‖ := by
    have h : φ r ≠ 0 := by
      intro e
      have he := root_map hr φ
      rw [e] at he
      norm_num at he
    exact norm_pos_iff.mpr (mul_ne_zero (by norm_num) h)
  rw [quadratic_discr hr hF,Int.cast_ofNat,hc,log_pow,ht] at hh
  exact (log_le_log_iff (hn.trans_le (contact_lower P m hr hF hne hpair)) hn).mp
    (by simpa using hh)

theorem contact (hr : r^2 = 3) (hF : finrank ℚ F = 2) (hne : φ ≠ ψ)
    (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    ‖P.ev (m,φ) (P.eta (m,ψ))‖ = ‖2*φ r‖ :=
  le_antisymm (contact_upper P m hr hF hne hpair) (contact_lower P m hr hF hne hpair)

end Erdos364.Relative
