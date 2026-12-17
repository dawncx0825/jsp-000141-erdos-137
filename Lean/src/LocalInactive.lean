import LocalTwo
import LocalPadic

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField NumberField OAI.NumberTheory.Beal.Jets Real
noncomputable section
variable {p : Nat.Primes} {n : ℕ}

private lemma noSquare (hn : 0 < n) (hd : ¬ p.val^2 ∣ n) :
    ¬2 ≤ n.factorization p.val := mt (p.prop.pow_dvd_iff_le_factorization hn.ne').mpr hd

private lemma scaleWeak (hn : 0 < n) (hd : ¬ p.val^2 ∣ n) :
    scaleD n p = if p.val = 2 ∨ p.val = 3 then
      (if p.val ∣ n then -(log p.val/2) else -log p.val) else 0 := by
  have hm := noSquare hn hd
  have h1 : n.factorization p.val = 1 ↔ p.val ∣ n := by
    rw [p.prop.dvd_iff_one_le_factorization hn.ne']
    omega
  rw [scaleD,Mixed.weakJet,Mixed.jet,ite_eq_right hm,if_congr h1 rfl rfl]
  split_ifs <;> first | contradiction | omega | norm_num <;> ring

theorem inactiveBound {r I z : ℂ_[p]} {J : Jet ℂ_[p] ℂ_[p]}
    (hn : 1 < n) (hd : ¬ p.val^2 ∣ n)
    (hs : 5 ≤ p.val → p.val ∣ (n-1)*(n+1) → p.val^2 ∣ (n-1)*(n+1))
    (hr : r^2 = 3) (hg : J.Good r) (hi : I^2 = -1) (hgi : J.Good I)
    (he : z^12-1 = 2*I*n*z^6) :
    exp (scaleD n p) ≤ 1 ∧ ‖J.D z‖*exp (scaleD n p) ≤ 1 := by
  rw [scaleWeak (by omega) hd]
  have hlog : 0 ≤ log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
  have hpr : exp (-log p.val) = ‖(p.val:ℂ_[p])‖ := by
    rw [exp_neg,exp_log (by exact_mod_cast p.prop.pos),norm_prime]
  have hlt := norm_prime_lt p
  by_cases h2 : p.val = 2
  · rw [ite_eq_left (Or.inl h2)]
    have hp : ‖(2:ℂ_[p])‖ < 1 := by simpa [h2] using hlt
    have hz := (atTwo hn hr hg hp hi hgi he).2
    split
    · rename_i he'
      rw [h2] at he'
      rw [ite_eq_left he'] at hz
      have hl : exp (-(log p.val/2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      exact ⟨hl,(mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hz⟩
    · rename_i he'
      rw [h2] at he'
      rw [ite_eq_right he'] at hz
      rw [hpr]
      exact ⟨hlt.le,by simpa [h2] using hz⟩
  by_cases h3 : p.val = 3
  · rw [ite_eq_left (Or.inr h3)]
    have hp : ‖(3:ℂ_[p])‖ < 1 := by simpa [h3] using hlt
    have hz := (atThree hn hr hg hp hi hgi he).2
    split
    · rename_i he'
      rw [h3] at he'
      rw [ite_eq_left he'] at hz
      have hr0 : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
      rw [← log_half hr h3,exp_log (norm_pos_iff.mpr hr0)]
      exact ⟨hg.1,hz⟩
    · rename_i he'
      rw [h3] at he'
      rw [ite_eq_right he'] at hz
      rw [hpr]
      exact ⟨hlt.le,by simpa [h3] using hz⟩
  have h5 : 5 ≤ p.val := by
    have := p.prop.two_le
    have h4 : p.val ≠ 4 := fun e => (show ¬Nat.Prime 4 by decide) (e ▸ p.prop)
    omega
  rw [ite_eq_right (not_or.mpr ⟨h2,h3⟩),exp_zero,mul_one]
  exact ⟨le_rfl,by simpa using (goodLarge hn p.prop h5 hlt (hs h5) hi hgi he).2.2⟩

variable {E K : Type} [Field E] [NumberField E] [Field K]
  [NumberField K] [Algebra E K] {u q : E} {r ζ I z : K}

theorem padicInactive (σ : E →+* ℂ_[p]) (hn : 1 < n) (hd : ¬ p.val^2 ∣ n)
    (hs : 5 ≤ p.val → p.val ∣ (n-1)*(n+1) → p.val^2 ∣ (n-1)*(n+1))
    (hu : u^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    let s := if atPlace σ q ≤ 1 then q else q⁻¹
    ‖σ s‖ ≤ exp (-scaleC n p) ∧
    ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ u) → ‖J.D (σ s)‖ ≤ exp (-scaleD n p) := by
  intro s
  have hu' : (σ u)^2 = 3 := by rw [← map_pow,hu,map_ofNat]
  obtain ⟨b,j,w,hb,hj,hw,hcoord⟩ := local_padic_row σ hz hi he hur hq
  have hw0 := Orbit.denom (Orbit.off_target hj (by omega : 0 < n) hw)
  have hrat : σ s = Jet.inactiveRatio (σ u) b w := by
    rw [inactive_coord hu' hb (local_padic_unit hj hw) hw0,← hcoord]
    simp only [s,atPlace_unit,apply_ite σ,map_inv₀]
  refine ⟨?_,?_⟩
  · rw [scaleC,Mixed.proximity,ite_eq_right (noSquare (by omega) hd),zero_mul,neg_zero,exp_zero]
    unfold s
    split
    · exact (atPlace_unit σ _).mp ‹_›
    · rename_i hq'
      have hx := lt_of_not_ge (mt (atPlace_unit σ _).mpr hq')
      rw [map_inv₀,norm_inv]
      exact (inv_lt_one_of_one_lt₀ hx).le
  intro J hg
  have hζ := Jet.good_zeta hu' hg hb
  have hgi : J.Good j := Jet.good_target hζ (Directions.primitive (by norm_num) (by norm_num) hu' hb)
    (by rw [show 12=2*6 by rfl,pow_mul,hj]; norm_num)
  obtain ⟨hl,hz'⟩ := inactiveBound hn hd hs hu' hg hj hgi hw
  rw [hrat,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact (Jet.inactive_ratio hu' hb (local_padic_unit hj hw) (exp_pos _) hl hg hζ hz').2

end
end Erdos137.Relative
#print axioms Erdos137.Relative.padicInactive
