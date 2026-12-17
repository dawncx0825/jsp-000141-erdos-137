import NeutralRule
import RelativePrime
import RelativeContact
import OAI.NumberTheory.Beal.JetBounds.Bridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Splitting over ℚ(√3) is detected by the two classes modulo twelve.
Only the implication needed to use a slot is required. -/

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets
open scoped Classical

lemma symbol_three (p : Nat.Primes) (h : split12 p ∨ inert12 p) :
    legendreSym p.val 3 = if split12 p then 1 else -1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 (h1 : p.val % 3 = 1) : legendreSym 3 p.val = 1 := by
    rw [legendreSym.mod, show (p.val : ℤ) % (↑(3:ℕ) : ℤ) = 1 by omega,legendreSym.at_one]
  have h2 (h2 : p.val % 3 = 2) : legendreSym 3 p.val = -1 := by
    rw [legendreSym.mod, show (p.val : ℤ) % (↑(3:ℕ) : ℤ) = 2 by omega]
    rw [legendreSym.eq_neg_one_iff]
    norm_num only [Int.cast_ofNat]
    rw [ZMod.euler_criterion 3 (by decide : (2:ZMod 3) ≠ 0)]
    decide
  have eq : legendreSym p.val 3 = legendreSym p.val (↑(3:ℕ) : ℤ) := by norm_num
  rw [eq]
  unfold split12 inert12 at *
  rcases h with (h|h)|(h|h)
  · rw [ite_eq_left (Or.inl h),← legendreSym.quadratic_reciprocity_one_mod_four (q:=3)
      (show p.val % 4 = 1 by omega) (by decide),h1 (by omega)]
  · rw [ite_eq_left (Or.inr h),legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p.val)
      (by decide) (by omega),h2 (by omega),neg_neg]
  · rw [ite_eq_right (by omega),← legendreSym.quadratic_reciprocity_one_mod_four (q:=3)
      (show p.val % 4 = 1 by omega) (by decide),h2 (by omega)]
  · rw [ite_eq_right (by omega),legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p.val)
      (by decide) (by omega),h1 (by omega)]

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

lemma frob_root [IsGalois ℚ K] (v : FinPlace K) (z : 𝓞 K) (hz : z^2 = 3)
    (h : split12 v.resPrime ∨ inert12 v.resPrime) :
    frob v (z:K) = if split12 v.resPrime then (z:K) else -(z:K) := by
  let p := v.resPrime.val
  let e := legendreSym p 3
  have h2 : 2 < p := by
    have hp := v.resPrime.prop.two_le
    unfold split12 inert12 at h
    dsimp [p]; omega
  have h3 : 3 < p := by unfold split12 inert12 at h; dsimp [p] at *; omega
  have hp : p % 2 = 1 := v.resPrime.prop.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have div : (p:ℤ) ∣ (3:ℤ)^(p/2) - e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold e
    rw [Int.cast_sub,Int.cast_pow,legendreSym.eq_pow,sub_self]
  have norm : v.abv ((3:K)^(p/2) - e) < 1 := by
    have hd := (v.abv_lt_one_iff _).mpr ((v.intCast_mem _).mpr div)
    change v.abv (algebraMap (𝓞 K) K _) < 1 at hd
    simpa only [map_intCast,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,map_sub,map_pow,map_ofNat] using hd
  have hs : (z:K)^2 = 3 := by
    change (algebraMap (𝓞 K) K z)^2 = _
    rw [← map_pow,hz,map_ofNat]
  have hpow : (z:K)^p = (3:K)^(p/2) * z := by
    rw [← hs,← pow_mul,← pow_succ,show 2*(p/2)+1 = p by omega]
  have ht : v.abv (frob v (z:K) - (e:K)*z) < 1 := by
    rw [show frob v (z:K) - (e:K)*z =
      (frob v (z:K) - (z:K)^p) + ((z:K)^p - (e:K)*z) by ring]
    apply (v.isNonarchimedean _ _).trans_lt
    refine max_lt (frob_spec v z) ?_
    rw [hpow,← sub_mul,map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one z)).trans_lt norm
  have he : (e:K)*z = if split12 v.resPrime then (z:K) else -(z:K) := by
    unfold e p
    rw [symbol_three _ h]
    split <;> simp
  rw [← he]
  have hsq : (frob v (z:K))^2 = ((e:K)*z)^2 := by
    rw [← map_pow,hs,map_ofNat,he]
    split <;> simp [hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hyes | hno
  · exact hyes
  have impossible : v.abv (12:K) < 1 := by
    have hd : (frob v (z:K) - (e:K)*z)^2 = 12 := by
      rw [hno,he]
      split <;> linear_combination 4*hs
    rw [← hd,map_pow]
    exact pow_lt_one₀ (v.abv.nonneg _) ht (by decide)
  have h12 : (12:𝓞 K) ∈ v.asIdeal := (v.abv_lt_one_iff _).mp
    (by change v.abv (algebraMap (𝓞 K) K 12) < 1; rwa [map_ofNat])
  have hp12 : p ∣ 12 := (v.natCast_mem 12).mp (by simpa using h12)
  have hprime : Nat.Prime p := v.resPrime.prop
  obtain h' | h' := hprime.dvd_mul.mp (show p ∣ 3 * 4 from hp12)
  · exact (h3.not_ge (Nat.le_of_dvd (by decide) h')).elim
  · have hh := Nat.le_of_dvd (by decide) h'
    have hh4 : p = 4 := by omega
    rw [hh4] at hprime
    exact (by decide : ¬ Nat.Prime 4) hprime |>.elim

namespace Input
variable (s : Input R K)
def root : 𝓞 K := RingOfIntegers.mapRingHom (algebraMap R K) s.r

lemma root_sq : s.root^2 = 3 := by rw [root,← map_pow,s.hr,map_ofNat]

def classFor (σ : Gal(K/ℚ)) : Nat.Primes → Prop :=
  if σ (s.root:K) = s.root then split12 else inert12

lemma classFor_result (h₁ : PrimeResult split12) (h₂ : PrimeResult inert12)
    (σ : Gal(K/ℚ)) : PrimeResult (s.classFor σ) := by
  unfold classFor
  split <;> assumption

lemma classFor_eq [IsGalois ℚ K] (v : FinPlace K) (σ : Gal(K/ℚ))
    (h : s.classFor σ v.resPrime) : frob v (s.root:K) = σ (s.root:K) := by
  unfold classFor at h
  split at h
  · rename_i hs
    rw [frob_root v _ s.root_sq (Or.inl h),ite_eq_left h,hs]
  · rename_i hs
    have hn : ¬split12 v.resPrime := by unfold split12 inert12 at *; omega
    rw [frob_root v _ s.root_sq (Or.inr h),ite_eq_right hn]
    have hn : (s.root:K)^2 = 3 := by
      change (algebraMap (𝓞 K) K s.root)^2 = _
      rw [← map_pow,s.root_sq,map_ofNat]
    exact ((sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ (s.root:K))^2 = (s.root:K)^2 by
      rw [← map_pow,hn,map_ofNat])).resolve_left hs).symm

lemma exists_slot [IsGalois ℚ K] (v : FinPlace K) (σ : Gal(K/ℚ))
    (h : s.classFor σ v.resPrime) : ∃ τ : Gal(K/R), absAut τ = σ⁻¹ * frob v := by
  let a := σ⁻¹ * frob v
  let φ := (emb v 1).comp (algebraMap R K)
  let ψ := (emb v 1).comp (a.toRingEquiv.toRingHom.comp (algebraMap R K))
  have hr : ψ s.r = φ s.r := by
    change emb v 1 (σ⁻¹ (frob v (s.root:K))) = emb v 1 (s.root:K)
    rw [s.classFor_eq v σ h]
    simp
  have he : ψ = φ := by
    obtain ⟨ψ', hne, hall⟩ := partner s.hF φ
    rcases hall ψ with h | h
    · exact h
    rw [h,opposite_root s.hr s.hF hne hall] at hr
    have hz := root_map s.hr φ
    have h0 : φ s.r = 0 := neg_eq_self.mp hr
    rw [h0] at hz
    norm_num at hz
  have ha (x : R) : a (algebraMap R K x) = algebraMap R K x :=
    (emb v 1).injective (RingHom.congr_fun he x)
  refine ⟨{ a.toRingEquiv with commutes' := ha },?_⟩
  ext x
  rfl

end Input
end Erdos364.Relative
