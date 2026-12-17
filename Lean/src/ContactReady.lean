import ContactGraded

namespace Erdos137.Relative
open NumberField Real Finset Module Erdos364.Relative OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

/- The finite-place part of the relative estimate for the actual mixed flags.
At each place, Selected.real_minors realizes the integrand from below to any
prescribed tolerance, using the normalized active rows in FullTurn.graded. -/
include hF in
theorem mixed_finite (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
    (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)
    (extra : Finset (FinPlace E)) :
    ∃ (z : Fin 2 → 𝓞 E) (D : ∀ p, LocalPair F E p)
      (X : ∀ v, Selected v (D v.resPrime) z (mixedFlag n r hr q i v))
      (T : Finset (FinPlace E)), (z 0:E) ≠ 0 ∧ (z 1:E) = (z 0:E)*q ∧
      extra ⊆ T ∧ baseSupport E n ⊆ T ∧ ∀ S : Finset (FinPlace E), T ⊆ S →
      finrank F E * (pivotSum E n + deltaMass E) ≤
        (∑ v ∈ S, v.place.weight * (X v).pivot) ∧
      (∑ v ∈ S, v.place.weight * (D v.resPrime).cut (emb v 1)) ≤
        finrank F E * (contactSum E n + deltaMass E) ∧
      ∀ m, Scalar.index m * (finrank F E * (pivotSum E n + deltaMass E) -
          finrank F E * (contactSum E n + deltaMass E)/2) ≤
        ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
          (X v).rate m t (scaleW n v.resPrime/t)) := by
  obtain ⟨z,D,X,hz,hq,hx⟩ := selected_family hr hF q (mixedFlag n r hr q i) hf
  obtain ⟨T,he,ht,h⟩ := finite_packet (n:=n) hr hF X extra (fun v => (hx v).1)
  refine ⟨z,D,X,T,hz,hq,he,ht,fun S hs => ?_⟩
  obtain ⟨hp,hc,hm⟩ := h S hs
  refine ⟨hp,hc,fun m => (hm m).trans_eq ?_⟩
  exact sum_congr rfl fun v _ => congrArg (v.place.weight * ·) ((X v).rate_integral m).symm

end
end Erdos137.Relative
#print axioms Erdos137.Relative.mixed_finite
#print axioms Erdos137.Relative.Selected.real_minors
#print axioms Erdos137.Relative.FullTurn.graded
