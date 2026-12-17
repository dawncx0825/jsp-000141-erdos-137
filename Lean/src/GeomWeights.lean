import GeomFiltered
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open scoped Classical
noncomputable section

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  (j : E →+* L) {n : ℕ}

def belowPlace (w : FinitePlace L) : FinitePlace E := ((place w).comap j).mathlib

theorem place_recover (v : FinPlace E) : place v.mathlib = v :=
  FinitePlace.equivHeightOneSpectrum.apply_symm_apply v

theorem below_place (w : FinitePlace L) : place (belowPlace j w) = (place w).comap j :=
  place_recover _

theorem below_prime (w : FinitePlace L) : prime (belowPlace j w) = prime w := by
  rw [prime,below_place,FinPlace.resPrime_comap,prime]

theorem represented_iff (v : FinitePlace E) : v ∈ represented E n ↔ prime v ∈ Mixed.support n := by
  constructor
  · intro hv
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    rwa [prime_unique (prime_prime _) (Mixed.prime_support n p hp) (prime_above _) hv]
  · exact fun h => mem_biUnion.mpr ⟨_,h,prime_above v⟩

theorem below_represented (w : FinitePlace L) :
    belowPlace j w ∈ represented E n ↔ w ∈ represented L n := by
  rw [represented_iff,represented_iff,below_prime]

theorem measure_above (v : FinitePlace E) (hv : v ∈ represented E n) :
    (∑ w ∈ represented L n with belowPlace j w = v, measure w) = measure v := by
  have h : ∑ w : FinPlace.Above j (place v), w.val.place.weight = measure v := by
    rw [measure,← Place.sum_weight_above j (place v).place,
      ← (FinPlace.aboveEquiv j (place v)).sum_comp]
    rfl
  rw [← h]
  let g : FinPlace.Above j (place v) → FinitePlace L := fun w => w.val.mathlib
  have hg (w : FinPlace.Above j (place v)) : belowPlace j (g w) = v := by
    rw [belowPlace,show place (g w) = w.val from place_recover _,w.property,place_mathlib]
  symm
  apply sum_bij (fun w _ => g w)
  · intro w _
    exact mem_filter.mpr ⟨(below_represented j _).mp (by rw [hg];exact hv),hg w⟩
  · intro w _ u _ hwu
    exact Subtype.ext (FinitePlace.equivHeightOneSpectrum.symm.injective hwu)
  · intro w hw
    have he : (place w).comap j = place v := by
      rw [← below_place,(mem_filter.mp hw).2]
    exact ⟨⟨place w,he⟩,mem_univ _,place_mathlib _⟩
  · intro w _
    rw [measure,show place (g w) = w.val from place_recover _]

/-- All finite sums are unchanged after pulling a function on the
original places through an arbitrary field embedding. -/
theorem pull_sum (n : ℕ) (f : FinitePlace E → ℝ) :
    (∑ w ∈ represented L n, measure w * f (belowPlace j w)) =
      ∑ v ∈ represented E n, measure v * f v := by
  have h : Set.MapsTo (belowPlace j) (represented L n) (represented E n) :=
    fun _ hw => (below_represented j _).mpr hw
  rw [← sum_fiberwise_of_maps_to h (fun w => measure w * f (belowPlace j w))]
  refine sum_congr rfl fun v hv => ?_
  rw [← measure_above j v hv,sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

include j in
theorem pull_pivot (n : ℕ) : pivotSum L n = pivotSum E n := by
  rw [pivotSum,pivotSum,← pull_sum j n (gainAt n)]
  simp only [gainAt,below_place,FinPlace.resPrime_comap]

include j in
theorem pull_contact (n : ℕ) : contactSum L n = contactSum E n := by
  rw [contactSum,contactSum,← pull_sum j n (fun v => Mixed.contact (prime v))]
  simp only [below_prime]

include j in
theorem pull_charge (n : ℕ) : chargeSum L n = chargeSum E n := by
  rw [chargeSum,chargeSum,← pull_sum j n (chargeAt n)]
  simp only [chargeAt,below_place,FinPlace.resPrime_comap]

theorem pull_wedge (i : FinitePlace E → Fin 12) (hw : WedgeBound n i) :
    WedgeBound n (fun w => i (belowPlace j w)) := by
  intro k
  refine le_trans (le_of_eq ?_) (hw k)
  rw [sum_filter,sum_filter]
  have h := pull_sum j n (fun v => if i v = k then
      Mixed.proximity (prime v) (n.factorization (prime v))*log (prime v) else 0)
  simpa only [proximityMass,below_prime,mul_ite,mul_zero] using h

end
end Erdos137.Relative
#print axioms Erdos137.Relative.measure_above
#print axioms Erdos137.Relative.pull_pivot
#print axioms Erdos137.Relative.pull_contact
#print axioms Erdos137.Relative.pull_charge
#print axioms Erdos137.Relative.pull_wedge
