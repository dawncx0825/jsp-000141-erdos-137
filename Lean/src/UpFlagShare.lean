import UpUnique
import UpMixedBoxes

namespace Erdos137.Up
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.Quadratic
open NumberField Finset Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row)
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] {r : 𝓞 F} (hr : r^2=3) (a : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (S : Finset (FinPlace E)) (hs : baseSupport E a ⊆ S)
  (φ : Gal(E/ℚ)) (D : Band) (x : Row E)

local notation "fl" => mixedFlag a r hr q i

include hs in
theorem weighted_sum (f : FinitePlace E → ℝ) :
    weighted S (fun v => (fl v).w * f v.mathlib) =
      ∑ v ∈ represented E a, StableBase.mass a v * f v := by
  rw [weighted,← sum_subset hs]
  · rw [baseSupport,sum_image (show Function.Injective (Erdos137.Relative.place (E := E)) from FinitePlace.equivHeightOneSpectrum.injective).injOn]
    refine sum_congr rfl fun v _ => ?_
    rw [place_mathlib,← mul_assoc]
    rfl
  · intro v _ hv
    change v.place.weight * (scaleW a v.resPrime * _) = _
    rw [(extra_null hv).1,zero_mul,mul_zero]

include hs in
theorem flag_total (hw : WedgeBound a i) : flagMass S fl = Mixed.totalWeight a := by
  have he := weighted_sum hr a q i S hs (fun _ => 1)
  simp only [mul_one] at he
  unfold flagMass
  rw [he,← slot_sum E a (StableBase.mass a)]
  exact (realFrame i hw).sum_w

theorem inactive_zero {p : Nat.Primes} (h : ¬ p.val^2 ∣ a) : scaleW a p = 0 := by
  have ha : a ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have h₀ := mt (p.prop.pow_dvd_iff_le_factorization ha).mpr h
  simp [scaleW,Mixed.weight,Mixed.proximity,h₀]

theorem flag_hit (hu : (algebraMap F E (r:F))^2 = 3) (hx : x ≠ 0) :
    ∃ j, ∀ v, flagLine φ D fl x v ≤
      (fl v).w * (if i v.mathlib = j then 1 else 0) := by
  have hm : φ.symm (x 0) ≠ 0 ∨ φ.symm (x 1) ≠ 0 := by
    by_contra! h
    have hh : x 0 = 0 ∧ x 1 = 0 := by simpa using h
    apply hx
    funext k
    fin_cases k
    · exact hh.1
    · exact hh.2
  obtain ⟨j,hj⟩ : ∃ j : Fin 12, ∀ k, incident (embed hu) sq_root (φ.symm (x 0)) (φ.symm (x 1)) k → k = j := by
    by_cases h : ∃ j, incident (embed hu) sq_root (φ.symm (x 0)) (φ.symm (x 1)) j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ hk => unique_hit hu hm hk hj⟩
    exact ⟨0,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  refine ⟨j,fun v => ?_⟩
  unfold flagLine
  split
  · rename_i he
    by_cases hv : v.resPrime.val^2 ∣ a
    · rw [ite_eq_left (hj _ (hit_dir hr a q i φ D x v hv hu he)),mul_one]
    · rw [show (fl v).w = 0 from inactive_zero a hv,zero_mul]
  · exact mul_nonneg (fl v).w_nonneg (by split <;> norm_num)

end
end Erdos137.Up
#print axioms Erdos137.Up.flag_hit
#print axioms Erdos137.Up.flag_total
