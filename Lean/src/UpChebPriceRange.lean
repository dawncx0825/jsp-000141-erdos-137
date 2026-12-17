import UpChebPriceSelect
import OAI.NumberTheory.Beal.NeutralSubstitution.Cooling
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open NeutralSubstitution (finitePart finitePart_mean primePart primePart_mean
  prime_pos prime_log_pos)
open PrimeEstimate

def oldPrimes (b : ℝ) (D : Band) := primes (log D.hi) \ primes (log (D.lo / b))

theorem mem_oldPrimes {p : Nat.Primes} {D : Band} :
    p ∈ oldPrimes b D ↔ log (D.lo/b) < log p.val ∧ log p.val ≤ log D.hi := by
  refine Iff.trans Finset.mem_sdiff ?_
  rw [mem_primes,mem_primes,not_le,and_comm]

theorem old_mertens (hpnt : Result) (hb : 1 < b) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∑ p ∈ oldPrimes b D, log p.val / p.val ≤ D.len + log b + 1 := by
  obtain ⟨c,hc,h⟩ := hpnt.mertens
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  have hb' : 0 < b := zero_lt_one.trans hb
  refine ⟨exp B * b, fun D hD => ?_⟩
  have hr := div_pos D.pos hb'
  have h₁ := (le_log_iff_exp_le hr).mpr ((le_div_iff₀ hb').mpr hD)
  have h₂ := log_le_log hr ((div_le_self D.pos.le hb.le).trans D.lt.le)
  have h₃ := hB _ h₁ _ h₂ (oldPrimes b D)
    (fun p hl hu => mem_oldPrimes.mpr ⟨hl,hu.le⟩)
    (fun p hp => ⟨(mem_oldPrimes.mp hp).1.le,(mem_oldPrimes.mp hp).2⟩)
  have h₄ := (abs_le.mp h₃).2.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _)))
  rw [log_div D.pos.ne' hb'.ne'] at h₄
  rw [Band.len_eq]
  linarith

omit [IsGalois ℚ E] in
theorem old_weights (U : Finset (FinPlace E)) (P : Finset Nat.Primes)
    (hu : ∀ v ∈ U, v.resPrime ∈ P) :
    weighted U (fun v => log v.resPrime.val / v.resPrime.val) ≤ ∑ p ∈ P, log p.val / p.val := by
  refine (finitePart_mean U (fun v => log v.resPrime.val / v.resPrime.val)).le
    (primePart_mean E P (fun p => log p.val / p.val)) ?_
  rintro (v|v)
  · exact le_rfl
  rw [finitePart,primePart]
  by_cases h : v ∈ U
  · simp only [ite_eq_left h,ite_eq_left (hu v h),le_refl]
  rw [ite_eq_right h]
  split
  · exact (div_pos (prime_log_pos _) (prime_pos _)).le
  exact le_rfl

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_weights
#print axioms Erdos137.PrimeSplit.old_mertens
