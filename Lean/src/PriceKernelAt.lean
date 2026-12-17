import PriceSame
import ShiftRam

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative Erdos364.Stability
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical ArithmeticFunction
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) (P : Prism v.resPrime E)

def rawEdge (k : ℕ) (f : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) : ℝ :=
  let _ := finiteAt v
  oriented v.asIdeal k f

theorem raw_shift (k : ℕ) (f : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) :
    log v.resPrime.val * rawEdge v k f =
      ∑ h, ∑ g, shiftFee v k g h * f g h := by
  simp only [rawEdge,oriented,inert_card,shift_weighted,← sum_div,← mul_sum]
  rw [div_mul_eq_mul_div,mul_div_assoc',sum_comm]
  conv_rhs => rw [sum_comm]
  congr 2
  refine sum_congr rfl fun σ _ => ?_
  let b := (arith v)^k * σ.val
  simpa only [Equiv.coe_mulLeft,inv_mul_cancel_left] using!
    Equiv.sum_comp (Equiv.mulLeft b) (fun g => f (b⁻¹*g) g)

theorem edge_power (X : ℝ) (S : Actual E) {k : ℕ} (hk : 0 < k) :
    log v.resPrime.val * localEdge 1 X S S (v.resPrime.val^k) v.mathlib =
      ∑ h, ∑ g, shiftFee v k g h *
        contact 1 X (S h).eval (S g).eval (v.resPrime.val^k) := by
  have hp := v.resPrime.prop
  let f := fun g h => contact 1 X (S h).eval (S g).eval (v.resPrime.val^k)
  change _ * rawEdge (Relative.place v.mathlib)
    ((v.resPrime.val^k).factorization (v.resPrime.val^k).minFac) f = _
  rw [place_back,hp.pow_minFac hk.ne',Nat.factorization_pow_self hp]
  exact raw_shift v k f

omit [IsGalois ℚ E] in
theorem above_shift {n : ℕ} (hn : Λ n ≠ 0) :
    v.mathlib ∈ above E n.minFac ↔ v.resPrime.val ∣ n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  rw [hp.pow_minFac hk.ne']
  constructor
  · intro hv
    have he := prime_unique (prime_prime v.mathlib) hp (prime_above _) hv
    rw [prime,place_back] at he
    rw [he]
    exact dvd_pow_self _ hk.ne'
  · intro hd
    have he := (Nat.prime_dvd_prime_iff_eq v.resPrime.prop hp).mp (v.resPrime.prop.dvd_of_dvd_pow hd)
    rw [← he]
    have hv := prime_above v.mathlib
    rw [prime,place_back] at hv
    exact hv

theorem atPlace_eq {X : ℝ} (hx : 1 ≤ X) (S : Actual E) :
    atPlace hζ 1 X S v.mathlib =
      (∑ k ∈ range (Nat.log v.resPrime.val ⌊X⌋₊), ∑ h, ∑ g, shiftFee v (k+1) g h *
        contact 1 X (S h).eval (S g).eval (v.resPrime.val^(k+1))) +
      (∑ g, ∑ h, sigmaFee v (parameter hζ v) g h * contact 1 X (S g).eval (S h).eval 1) / 2 := by
  rw [atPlace,nset,div_one]
  congr 1
  · have hh := ramified_sum v.resPrime.prop hx
      (fun n => localEdge 1 X S S n v.mathlib)
    rw [mul_sum] at hh
    refine Eq.trans ?_ (hh.trans (sum_congr rfl fun k _ => edge_power v X S (Nat.succ_pos k)))
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : Λ n = 0
    · simp [hn]
    · simp only [above_shift v hn]
  · rw [localSame]
    congr 1
    exact sum_congr rfl fun g _ =>
      (weightedAt hζ v g fun h => contact 1 X (S g).eval (S h).eval 1).symm

end
end Erdos137.Price
#print axioms Erdos137.Price.atPlace_eq
