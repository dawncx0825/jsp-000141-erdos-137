import RelativeContact
import CoverEmbedding
import Erdos137.MixedCosts

namespace Erdos137.Mixed
open NumberField Real OAI.NumberTheory.Beal.Jets IsUltrametricDist
open Erdos364.CoverField Erdos364.Relative
noncomputable section

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
  (P : Prism p F) (σ : F →+* ℂ_[p]) (r : 𝓞 F)

/-- An integral test element separates two different shifts. -/
theorem shift_lower (x : 𝓞 F) (s n : ℕ) :
    ‖σ x - (σ x)^(p.val^n)‖ ≤ ‖P.ev (s+n,σ) (P.eta (s,σ))‖ := by
  have hx : ‖σ x‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (s,σ) (P.of x)
  let z := P.of x - P.teich s (σ x)
  have hz : P.ev (s,σ) z = 0 := by
    simp only [z,map_sub,P.ev_of,P.ev_teich _ _ _ hx,sub_self]
  have ht : P.ev (s+n,σ) z = σ x - (σ x)^(p.val^n) := by
    rw [show z = _ from rfl,map_sub,P.ev_of,
      P.teich_consistent (P.isTeich_teich ..) s n σ σ, P.ev_teich _ _ _ hx]
  obtain ⟨w,hw⟩ := (P.ker _ _).mp hz
  rw [← ht,hw,map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

private theorem ramified_test (hr : r^2 = 3) (hp : p.val = 2 ∨ p.val = 3) :
    ∃ x : 𝓞 F, ‖σ x‖^2 = ‖(p.val:ℂ_[p])‖ := by
  have h := root_map hr σ
  rcases hp with h2|h3
  · refine ⟨1+r,?_⟩
    have hu : ‖2+σ r‖ = 1 := by
      have hr1 : ‖σ r‖ ≤ 1 := by
        rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (by decide : (2:ℕ) ≠ 0), ← norm_pow,h]
        simpa using norm_natCast_le_one ℂ_[p] 3
      have h2' : ‖(2:ℂ_[p])‖ ≤ 1 := by simpa using norm_natCast_le_one ℂ_[p] 2
      have hm := (norm_add_le_max (2:ℂ_[p]) (-(σ r))).trans
        (max_le h2' (by rwa [norm_neg]))
      have he : (2+σ r)*(2 + -σ r) = 1 := by linear_combination -h
      apply le_antisymm ((norm_add_le_max _ _).trans (max_le h2' hr1))
      simpa only [← norm_mul, he, norm_one] using
        (mul_le_of_le_one_right (norm_nonneg (2+σ r)) hm)
    have he : (1+σ r)^2 = 2*(2+σ r) := by linear_combination h
    have hm : σ (1+r:𝓞 F) = 1+σ r := by
      change σ (algebraMap (𝓞 F) F (1+r)) = _
      rw [map_add,map_one,map_add,map_one]
    rw [hm, ← norm_pow, he, norm_mul, hu, mul_one]
    norm_cast
    simp [h2]
  · refine ⟨r,?_⟩
    rw [← norm_pow,h]
    simp [h3]

theorem prism_ramified (hr : r^2 = 3) (s n : ℕ) (hn : 0 < n)
    (hp : p.val = 2 ∨ p.val = 3) :
    P.w (s+n,σ) (P.eta (s,σ)) ≤ log p.val / 2 / (p.val:ℝ)^(s+n) := by
  obtain ⟨x,hx⟩ := ramified_test σ r hr hp
  have hx0 : 0 < ‖σ x‖ := by
    have ht : 0 < ‖σ x‖^2 := by
      rw [hx]; exact norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)
    nlinarith [norm_nonneg (σ x)]
  have hx1 : ‖σ x‖ < 1 := by nlinarith [norm_prime_lt p]
  have hk : 1 < p.val^n := one_lt_pow₀ p.prop.one_lt hn.ne'
  have ht : ‖-((σ x)^(p.val^n))‖ < ‖σ x‖ := by
    simpa only [norm_neg,norm_pow,pow_one] using
      pow_lt_pow_right_of_lt_one₀ hx0 hx1 hk
  have hw := shift_lower P σ x s n
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le] at hw
  have he := congrArg log hx
  rw [log_pow,norm_prime,log_inv] at he
  push_cast at he
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [log_le_log hx0 hw]

private lemma unit_cast (n : ℕ) (h : p.val.Coprime n) : ‖(n:ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap',Padic.norm_natCast_eq_one_iff]
  exact h

theorem prism_inert (hr : r^2 = 3) (s : ℕ) (hi : p.val = 5 ∨ p.val = 7) :
    P.w (s+1,σ) (P.eta (s,σ)) = 0 := by
  have hm := root_map hr σ
  have hw := shift_lower P σ r s 1
  rw [pow_one] at hw
  have hz : ‖σ r - (σ r)^p.val‖^2 = 1 := by
    rw [← norm_pow]
    rcases hi with h|h
    · have hd : (σ r - σ r^5)^2 = ((192:ℕ):ℂ_[p]) := by
        rw [show σ r^5 = (σ r^2)^2 * σ r by ring,hm]
        push_cast
        linear_combination 64*hm
      rw [congrArg (fun n : ℕ => (σ r)^n) h,hd,unit_cast (p:=p) _ (by rw [h]; decide)]
    · have hd : (σ r - σ r^7)^2 = ((2028:ℕ):ℂ_[p]) := by
        rw [show σ r^7 = (σ r^2)^3 * σ r by ring,hm]
        push_cast
        linear_combination 676*hm
      rw [congrArg (fun n : ℕ => (σ r)^n) h,hd,unit_cast (p:=p) _ (by rw [h]; decide)]
  have hu : ‖P.ev (s+1,σ) (P.eta (s,σ))‖ = 1 := by
    apply le_antisymm (P.norm_ev_le_one ..)
    nlinarith [norm_nonneg (σ r - (σ r)^p.val)]
  simp [Prism.w,hu]

theorem prism_contact (hr : r^2 = 3) (s n : ℕ) (hn : 0 < n) (hu : 3*p.val^n < 25) :
    P.w (s+n,σ) (P.eta (s,σ)) ≤
      (if p.val = 2 ∨ p.val = 3 then log p.val / 2 / (p.val:ℝ)^(s+n) else 0) := by
  split
  · exact prism_ramified P σ r hr s n hn ‹_›
  · rename_i hd
    have h4 : 5 ≤ p.val := by
      have h2 := p.prop.two_le
      have hne : p.val ≠ 4 := fun e => (show ¬ Nat.Prime 4 by decide) (e ▸ p.prop)
      omega
    have hn1 : n = 1 := by
      by_contra h
      have h5 := (Nat.pow_le_pow_left h4 2).trans
        (Nat.pow_le_pow_right p.prop.pos (by omega : 2 ≤ n))
      omega
    subst n
    rw [pow_one] at hu
    have h6 : p.val ≠ 6 := fun e => (show ¬ Nat.Prime 6 by decide) (e ▸ p.prop)
    have h8 : p.val ≠ 8 := fun e => (show ¬ Nat.Prime 8 by decide) (e ▸ p.prop)
    exact (prism_inert P σ r hr s (by omega)).le

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.prism_contact
