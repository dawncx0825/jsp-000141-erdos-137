import UpFlags

namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith Real Module
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  {r : 𝓞 F} (hr : r^2 = 3) (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)

include hf in
theorem all_fits (x : Fin 2 → L) (hx : x 0 ≠ 0) (hxq : x 1 = x 0 * algebraMap E L q)
    (v : FinPlace L) :
    (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v).Fits r v x := by
  rw [flag_pull]
  exact fits _ _ _ q x hx hxq (hf ![1,q] (by simp) (by simp) _)

include hf in
theorem local_inequality [IsGalois ℚ L] (hF : finrank ℚ F = 2) (extra : Finset (FinPlace L)) :
    let j := algebraMap E L
    let flags := mixedFlag n r hr (j q) (i ∘ belowPlace j)
    ∃ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z (flags v))
      (T : Finset (FinPlace L)), (z 0:L) ≠ 0 ∧ (z 1:L) = (z 0:L)*j q ∧
      extra ⊆ T ∧ baseSupport L n ⊆ T ∧ ∀ S : Finset (FinPlace L), T ⊆ S →
      ∀ m, index m * (finrank F L * (pivotSum L n + deltaMass L) -
          finrank F L * (contactSum L n + deltaMass L)/2) ≤
        ∑ v ∈ S, v.place.weight * (∫ t in (1/(v.resPrime.val:ℝ))..1,
          (X v).rate m t (scaleW n v.resPrime/t)) := by
  intro j flags
  obtain ⟨z,D,X,T,hz,hq,he,ht,h⟩ := mixed_finite hr hF n (j q) (i ∘ belowPlace j)
    (all_fits hr n q i hf) extra
  exact ⟨z,D,X,T,hz,hq,he,ht,fun S hs => (h S hs).2.2⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.all_fits
#print axioms Erdos137.Up.local_inequality
