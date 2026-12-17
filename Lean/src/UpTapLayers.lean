import UpTapBoost
import OAI.NumberTheory.Beal.NeutralSubstitution.DenominatorCost
/- Arbitrary order in place of the two layers in OpenAI math d8a83e95,
   NeutralSubstitution/DenominatorCost and Erdos364.Relative.NeutralRows. -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField Profile ProbeCalculus.BProbe
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Jets.Frame L.series P b} {x : W.Val (fun _ => 𝓞 K)}
variable {c : Cut} {f : ℝ → ℝ}

open Real NeutralSubstitution
variable {I I₀ D : Band} {δ : ℝ} {j : ℕ} {p : Nat.Primes}

theorem span_hit (h : I ≤ I₀) (hp : p ∈ denominators I D) :
    p ∈ denominators I₀ D := by
  obtain ⟨h₁,h₂⟩ := Band.le_iff.mp h
  obtain ⟨hl,hu⟩ := mem_denominators.mp hp
  exact mem_denominators.mpr ⟨(mul_le_mul_of_nonneg_left h₁ (prime_pos _).le).trans hl,
    hu.trans_le (mul_le_mul_of_nonneg_left h₂ (prime_pos _).le)⟩

theorem allowance (hδ : 0 < δ) (hj : j*δ ≤ 2) (hp : p ∈ denominators I₀ D)
    {u : ℝ} (hu : u ∈ D) :
    (j:ℝ) * log p.val / u ≤ cooling I₀ δ p := by
  apply le_of_mul_le_mul_right _ hδ
  rw [div_mul_eq_mul_div,mul_right_comm]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj (prime_log_pos _).le)
    (D.pos.le.trans hu.1)).trans (cooling_budget hδ hp hu)

theorem layers [IsGalois ℚ K] [Profiles] (lower : Lower K)
    (hI : I ≤ I₀) (hj : j*δ ≤ 2)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hp : v.resPrime ∈ denominators I D)
    {a t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I₀ δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)}
    (hx : Feed W c ⟨τ, I.scale κ hk⟩ j (a*(t + 1)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * ((j:ℝ) * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hp0 := prime_pos v.resPrime
  have hlow := mul_nonneg hk.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (prime_log_pos v.resPrime).le)
  refine boost j lower hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow hr.le)),
        add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ hp0]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      rw [mul_one]
      exact le_trans (by field_simp; exact le_rfl) (allowance hδ hj (span_hit hI hp) hm)
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)

end
end Erdos137.Taps
#print axioms Erdos137.Taps.allowance
#print axioms Erdos137.Taps.layers
