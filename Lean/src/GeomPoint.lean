import GeomLines

namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open NumberField Real Finset
open scoped Classical
noncomputable section

/-- The integral quadratic generator, in the defining subfield.
Its two images in the tower reduce by definition. -/
def integralRoot {K : Type} [Field K] [NumberField K] {r : K} (hr : r^2 = 3) :
    𝓞 (base r) :=
  let u : base r := ⟨r,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have h : u^2 = 3 := by
    apply (algebraMap (base r) K).injective
    rw [map_pow,map_ofNat]
    exact hr
  ⟨u,IsIntegral.of_pow (n:=2) (by decide) (by
    rw [h]
    simpa using (isIntegral_natCast (B:=base r) (R:=ℤ) 3))⟩

theorem integralRoot_sq {K : Type} [Field K] [NumberField K] {r : K} (hr : r^2=3) :
    (integralRoot hr)^2 = 3 := by
  apply Subtype.ext
  change algebraMap (𝓞 (base r)) (base r) ((integralRoot hr)^2) =
    algebraMap (𝓞 (base r)) (base r) 3
  rw [map_pow,map_ofNat]
  apply (algebraMap (base r) K).injective
  rw [map_pow,map_ofNat]
  exact hr

theorem integralRoot_map {K : Type} [Field K] [NumberField K] {r : K} (q : K) (hr : r^2=3) :
    algebraMap (base r) (point r q) (integralRoot hr : base r) = rootAt r q := rfl

theorem integralRoot_tower {K : Type} [Field K] [NumberField K] {r : K} (q : K) (hr : r^2=3) :
    algebraMap (point r q) K (algebraMap (base r) (point r q) (integralRoot hr : base r)) = r := rfl

/-- Point-field height with the non-archimedean contribution subtracted
from the mean row length. The scale of the row is arbitrary. -/
def HeightFormula {E : Type} [Field E] [NumberField E] (n : ℕ) (u q : E) : Prop :=
  ∃ hu : form u q ≠ 0,
    ∀ (x : E) (hx : x ≠ 0) (s : Finset (FinitePlace E)), places x hx ⊆ s →
      places (form u q) hu ⊆ s →
      rowMean n u q x - (∑ v ∈ s, delta v x (x*q)/degree E) = Mixed.pointHeight n

def FlagHeights {E : Type} [Field E] [NumberField E] (u : E) : Prop :=
  ∀ j : Fin 12, (∑ v : InfinitePlace E, (v.mult:ℝ)*flagLog u j v)/degree E = log 2/2

theorem pointFieldHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {r ζ I z : K} (hn : 1 < n) (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    let q := Orbit.coord r ζ z
    HeightFormula n (rootAt r q) (generator r q) := by
  intro q
  obtain ⟨hu,hint⟩ := generator_form hn hr hz hi he
  refine ⟨hu,?_⟩
  intro x hx s hs ht
  rw [row_identity n (rootAt_sq q hr) hu hint hx s hs ht,sub_sub_cancel]
  rfl

/-- Specialized mixed-order comparison on the actual point field.
The geometric hypotheses below are all constructed in places_of_geometry.
The scalar comparison in the conclusion is still required. -/
def GeometricInput : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {a : ℕ}, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*(a+1:ℕ)*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  IsGalois ℚ E → IsTotallyComplex E → IsTotallyReal (base r) →
  Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E → Module.finrank (base r) E ≤ 12 →
  HeightFormula (a+1) (rootAt r q) (generator r q) → FlagHeights (rootAt r q) →
  ∀ (i : FinitePlace E → Fin 12) (hw : WedgeBound (a+1) i),
    (∀ v, projected (rootAt_sq q hr) (generator r q) (a+1) v (i v)) →
    FlagStable (realFrame i hw) hr → MarkedStable r q →
    (realFrame i hw).WeakComparison

theorem places_of_geometry (h : GeometricInput) : MixedRestrictedPlaces := by
  intro a ha hrst hb
  let n := a+1
  have hn : 1 < n := by unfold n; omega
  obtain ⟨K,f,nf,hg,hc,r,ζ,I,z,hr,hζ,hi,he,hI⟩ := exists_complex n
  let q := Orbit.coord r ζ z
  let E := point r q
  have hk := point_lower hn hr hζ hi he
  have hk' := point_degree hn hζ hi he hI
  have hg' := point_galois (by omega : 0 < n) hr hζ hi he hI
  have hc' := point_complex hn hr hζ hi he
  let _ : IsGalois ℚ E := hg'
  let _ : IsGalois (base r) E := IsGalois.tower_top_of_isGalois ℚ (base r) E
  obtain ⟨i,hp,hw⟩ := fittedFrame (q:=generator r q) hn (rootAt_sq q hr) hr hζ hi he rfl rfl
  refine ⟨realFrame i hw,?_⟩
  intro hs
  exact h ha hrst hb hr hζ hi he hI hg' hc' (base_totally_real hr) (base_degree hr)
    hk hk' (pointFieldHeight hn hr hζ hi he) (mean_flagLog (rootAt_sq q hr))
    i hw hp (flag_stable _ hs hr hζ) (marked_stable hk)

theorem restricted_of_geometry (h : GeometricInput) : MixedRestricted :=
  mixedRestricted_of_places (places_of_geometry h)

theorem mixedInput_of_geometry (h : GeometricInput) : MixedInput :=
  mixedInput_of_restricted (restricted_of_geometry h)

theorem heightInput_of_geometry (h : GeometricInput) : HeightInput :=
  heightInput_of_mixed (mixedInput_of_geometry h)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.pointFieldHeight
#print axioms Erdos137.Relative.places_of_geometry
#print axioms Erdos137.Relative.heightInput_of_geometry
#print axioms Erdos137.Relative.integralRoot_sq
