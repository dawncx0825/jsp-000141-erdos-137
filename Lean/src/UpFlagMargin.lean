import UpFlagShare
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


theorem flag_margin (hw : WedgeBound a i) (hstable : (realFrame i hw).Stable)
    (hu : (algebraMap F E (r:F))^2 = 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S, baseSupport E a ⊆ S → ∀ (φ : Gal(E/ℚ)) (D : Band)
      (x : Row E), x ≠ 0 →
      weighted S (flagLine φ D fl x) ≤ flagMass S fl/2 - 2*ε := by
  let J (j : Fin 12) := ∑ w ∈ represented E a with i w = j, StableBase.mass a w
  obtain ⟨j,_,hj⟩ := exists_max_image univ J univ_nonempty
  have he : J j < Mixed.totalWeight a/2 := by
    have hj' := hstable j
    rw [Mixed.Frame.sum_w] at hj'
    unfold J
    rw [← slot_filter E a (fun w => i w = j) (StableBase.mass a)]
    exact hj'
  refine ⟨(Mixed.totalWeight a/2 - J j)/2,half_pos (sub_pos.mpr he),?_⟩
  intro s h φ D x hx
  obtain ⟨k,hk⟩ := flag_hit hr a q i φ D x hu hx
  rw [flag_total hr a q i s h hw]
  have hh := weighted_sum hr a q i s h (fun w => if i w = k then 1 else 0)
  have h₁ : weighted s (flagLine φ D fl x) ≤ J k := by
    apply le_trans _ (le_of_eq (show weighted s (fun v => (fl v).w *
      (if i v.mathlib = k then 1 else 0)) = J k by
        rw [hh]
        simp only [J,sum_filter,mul_ite,mul_one,mul_zero]))
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hk v) v.place.weight_pos.le
  linarith [hj k (mem_univ _)]

end
end Erdos137.Up
#print axioms Erdos137.Up.flag_margin
