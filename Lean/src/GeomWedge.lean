import JSP300.CoverFieldWeights
import JSP300.PointIndex
import CoverRows
import Erdos137.MixedRestricted

/- Transfer the wedge estimate of Erdos364 to the mixed orders.
A simple prime in the centre is given zero proximity, even above 2 or 3. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField NumberField Real Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {n : ℕ} {r ζ I z : K}

def place (v : FinitePlace E) : FinPlace E := FinitePlace.equivHeightOneSpectrum v
def prime (v : FinitePlace E) : ℕ := (place v).resPrime.val
def measure (v : FinitePlace E) : ℝ := (place v).place.weight

theorem place_mathlib (v : FinitePlace E) : (place v).mathlib = v :=
  FinitePlace.equivHeightOneSpectrum.symm_apply_apply v

theorem prime_prime (v : FinitePlace E) : (prime v).Prime := (place v).resPrime.prop

theorem prime_above (v : FinitePlace E) : v ∈ above E (prime v) := by
  have h := mathlib_above (place v)
  rw [place_mathlib] at h
  exact h

theorem ell_measure (v : FinitePlace E) : ell v (prime v) = measure v * log (prime v) := by
  have h := ell_mathlib (place v)
  rw [place_mathlib] at h
  exact h

theorem measure_pos (v : FinitePlace E) : 0 < measure v := by
  have h := ell_pos (prime_prime v) (prime_above v)
  rw [ell_measure] at h
  exact pos_of_mul_pos_left h (log_nonneg (by exact_mod_cast (prime_prime v).one_lt.le))

theorem active_iff_pos (hn : 1 < n) (v : FinitePlace E) :
    v ∈ active E n hn ↔ 0 < n.factorization (prime v) := by
  have he := local_nat (prime_prime v) (prime_above v) (by omega : n ≠ 0)
  rw [active,mem_places,he]
  constructor
  · intro h
    exact Nat.pos_of_ne_zero fun hz => h (by rw [hz,pow_zero])
  · intro h
    exact (pow_lt_one₀ (show 0 ≤ v (prime v) from AbsoluteValue.nonneg _ _)
      (at_prime (prime_prime v) (prime_above v)) h.ne').ne

theorem active_mass_nonneg (hn : 1 < n) (v : FinitePlace E) (hv : v ∈ active E n hn) :
    0 ≤ mass n v := by
  rw [mass_eq (prime_prime v) (prime_above v) (by omega)]
  apply mul_nonneg _ (ell_pos (prime_prime v) (prime_above v)).le
  have hp : (1:ℝ) ≤ n.factorization (prime v) := by
    exact_mod_cast (active_iff_pos hn v).mp hv
  unfold cp
  split <;> linarith

def proximityMass (n : ℕ) (v : FinitePlace E) : ℝ :=
  measure v * (Mixed.proximity (prime v) (n.factorization (prime v))*log (prime v))

theorem proximityMass_le (hn : 1 < n) (v : FinitePlace E) :
    proximityMass n v ≤ if v ∈ active E n hn then mass n v else 0 := by
  by_cases hv : v ∈ active E n hn
  · rw [ite_eq_left hv]
    by_cases hm : 2 ≤ n.factorization (prime v)
    · rw [mass_eq (prime_prime v) (prime_above v) (by omega),ell_measure]
      unfold proximityMass Mixed.proximity cp
      rw [ite_eq_left hm]
      exact le_of_eq (by ring)
    · simpa only [proximityMass,Mixed.proximity,ite_eq_right hm,zero_mul,mul_zero] using
        active_mass_nonneg hn v hv
  · have hm : ¬2 ≤ n.factorization (prime v) :=
      fun h => hv ((active_iff_pos hn v).mpr (by omega))
    simp only [ite_eq_right hv,proximityMass,Mixed.proximity,ite_eq_right hm,zero_mul,mul_zero,le_refl]

/-- A bound for every finite selection of places of the point field. -/
theorem wedgeAt [Algebra E K] (hn : 1 < n) (hζ : IsPrimitiveRoot ζ 12)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (i : FinitePlace E → Fin 12) (hf : Fitted z ζ n (fun w => i (below E w)))
    (s : Finset (FinitePlace E)) (j : Fin 12) :
    (∑ v ∈ s with i v = j, proximityMass n v) ≤ Mixed.pointHeight n + log 2/2 := by
  have hd := mass_direction hn hζ hi he hf j
  have hh := descend_mass ((active K n hn).filter (fun w => i (below E w) = j))
    ((active E n hn).filter (fun v => i v = j))
    (fun w => by rw [mem_filter,mem_filter,active_below (E:=E)]) n
  rw [hh] at hd
  refine le_trans (sum_le_sum (fun v _ => proximityMass_le hn v)) ?_
  rw [← sum_filter]
  refine le_trans ?_ hd
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hs,ha⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨ha,(mem_filter.mp hs).2⟩
  · exact fun v hv _ => active_mass_nonneg hn v (mem_filter.mp hv).1

/-- The exact split row height including the finite-place correction. -/
theorem point_height (hn : 1 < n) (hr : r^2 = 3) (hq : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (a : K) (ha : a ≠ 0) (s : Finset (FinitePlace K)) (hs : places a ha ⊆ s) :
    meanSize z a - (∑ v ∈ s, delta v (a*(z+1)) (a*(ζ*z+(r-ζ)))/degree K) =
      Mixed.pointHeight n := by
  rw [height_identity ha hn hr hq hi he s hs,sub_sub_cancel]
  rfl

end
end Erdos137.Relative
#print axioms Erdos137.Relative.wedgeAt
#print axioms Erdos137.Relative.point_height
