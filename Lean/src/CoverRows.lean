import CoverPadic

namespace Erdos364.CoverField
open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith Stability Real
noncomputable section

variable {p : Nat.Primes} {n : ℕ} {E K : Type} [Field E] [NumberField E] [Field K]
  [NumberField K] [Algebra E K] {u q : E} {r ζ I z : K} {i : Fin 12}

lemma localW_nonneg (h : Triple n) (p : Nat.Primes) : 0 ≤ localW n p := by
  unfold localW
  split
  · rename_i hd
    have hn : n ≠ 0 := by have := h.big; omega
    have hm := (p.prop.pow_dvd_iff_le_factorization hn).mp (powerful_iff.mp h.mid _ p.prop hd)
    have ht : 0 ≤ cp p.val (n.factorization p.val) := by
      unfold cp
      split
      · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n.factorization p.val by omega))
      · positivity
    have hh : 0 ≤ Stability.factor
        (dp p.val (n.factorization p.val)/cp p.val (n.factorization p.val)) := by
      unfold Stability.factor
      positivity
    exact mul_nonneg (mul_nonneg hh ht) (log_nonneg (by exact_mod_cast p.prop.one_lt.le))
  · exact le_rfl

lemma localD_le (n : ℕ) (p : Nat.Primes) : localD n p ≤ localC n p := by
  have hlog : 0 ≤ log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
  unfold localD localC
  split
  · apply mul_le_mul_of_nonneg_right _ hlog
    unfold dp cp
    split_ifs <;> linarith
  · split <;> linarith

theorem realization (v : FinPlace E) :
    ∃ σ : E →+* ℂ_[v.resPrime], (PPlace.ofHom v.resPrime σ).val = v := by
  let P : PPlace E v.resPrime := ⟨v,rfl⟩
  let t := (P.extensionEquiv ℂ_[v.resPrime]).symm IsAlgClosed.lift
  exact ⟨t.val,congrArg Subtype.val t.property⟩

theorem mathlib_above (v : FinPlace E) : v.mathlib ∈ above E v.resPrime.val := by
  obtain ⟨σ,hσ⟩ := realization v
  have h : atPlace σ = v.mathlib := congrArg FinPlace.mathlib hσ
  rw [← h]
  exact atPlace_above σ

theorem active_iff_dvd (h : Triple n) (v : FinPlace E) :
    v.mathlib ∈ active E n h.big ↔ v.resPrime.val ∣ n := by
  constructor
  · intro hv
    obtain ⟨p,hp,hvp⟩ := active_above h hv
    rw [prime_unique v.resPrime.prop (Nat.mem_primeFactors.mp hp).1 (mathlib_above v) hvp]
    exact (Nat.mem_primeFactors.mp hp).2.1
  intro hd
  have hn : n ≠ 0 := by have := h.big; omega
  exact above_active h (Nat.mem_primeFactors.mpr ⟨v.resPrime.prop,hd,hn⟩) (mathlib_above v)

theorem ell_mathlib (v : FinPlace E) :
    ell v.mathlib v.resPrime.val = v.place.weight * log v.resPrime.val := by
  obtain ⟨σ,hσ⟩ := realization v
  have h := ell_atPlace σ
  unfold atPlace atDegree at h
  rw [hσ] at h
  exact h

lemma negative_estimate {x : ℂ_[p]} {D : ℝ} (J : Jet ℂ_[p] ℂ_[p])
    (hx : ‖x‖ ≤ D) (hd : ‖J.D x‖ ≤ D) : ‖J.D (-x)‖ ≤ D := by
  have h := J.add x (-x)
  rw [add_neg_cancel,J.D_zero,norm_neg,max_self] at h
  have h' := (IsUltrametricDist.norm_add_le_max (0-J.D x-J.D (-x)) (J.D x)).trans
    (max_le (h.trans hx) hd)
  rwa [show 0-J.D x-J.D (-x)+J.D x = -(J.D (-x)) by ring,norm_neg] at h'

theorem padic_inactive_signed (σ : E →+* ℂ_[p]) (h : Triple n) (hd : ¬p.val ∣ n)
    (hu : u^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    let s := if atPlace σ q ≤ 1 then q else -q⁻¹
    ‖σ s‖ ≤ exp (-localC n p) ∧
    ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ u) → ‖J.D (σ s)‖ ≤ exp (-localD n p) := by
  have ht := padic_inactive σ h hd hu hz hi he hur hq
  by_cases hc : atPlace σ q ≤ 1
  · simpa only [ite_eq_left hc] using ht
  simp only [ite_eq_right hc,map_neg,norm_neg] at ht ⊢
  exact ⟨ht.1, fun J hg => negative_estimate J
    (ht.1.trans (exp_le_exp.mpr (neg_le_neg (localD_le n p)))) (ht.2 J hg)⟩

end
end Erdos364.CoverField
