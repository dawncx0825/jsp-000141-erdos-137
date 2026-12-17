import GeomAverage
import LocalReduction

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open scoped Classical
noncomputable section

section sums
variable {K : Type} [Field K] [NumberField K] {r q ζ I z : K} {n : ℕ}

def flagVolume (ζ : K) (hr : r^2 = 3) (n : ℕ) (i : FinitePlace (point r q) → Fin 12) :=
  ∑ v ∈ represented (point r q) n, measure v *
    (scaleW n (place v).resPrime * metricHeight ζ
      (embed (rootAt_sq q hr) (basis (i v)).x)
      (embed (rootAt_sq q hr) (basis (i v)).y) (represented (point r q) n))

theorem flag_volume (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (n : ℕ) (i : FinitePlace (point r q) → Fin 12) :
    flagVolume ζ hr n i = chargeSum (point r q) n := by
  unfold flagVolume chargeSum chargeAt
  simp_rw [actual_flag_height hr hζ]

/-- Relative degree before enlargement is [E:F]. Every selected index
is replicated t times when passing to the larger extension.
The marked height sum and archimedean charges retain the actual labels. -/
def UniformBound (ζ : K) (hr : r^2=3) (n : ℕ) [IsTotallyReal (base r)]
    [IsGalois (base r) (point r q)] (i : FinitePlace (point r q) → Fin 12) : Prop :=
  let E := point r q
  ∀ ε : ℝ, 0 < ε → ∃ (t m : ℕ) (W : ℝ), 0 < t ∧ 0 < m ∧ W ≤ ε ∧
    let d := (t:ℝ)*Module.finrank (base r) E
    d*Scalar.index m*(pivotSum E n - contactSum E n/2 -
      (log 12/2)/4*(∫ x : ℝ, Mixed.profile x ^ 2) - 2*flagVolume ζ hr n i) ≤
        Scalar.index m*t*markVolume r ζ q + Scalar.index m/2*t*edgeVolume (base r) E +
          2*d*(m+1)*m^2*W + ε*(2*d)*Scalar.index m

theorem filteredOfUniformBound (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    let E := point r q
    ∀ [IsTotallyReal (base r)] [IsGalois (base r) E] [IsTotallyComplex E]
      (i : FinitePlace E → Fin 12), UniformBound ζ hr n i → FilteredBound E n := by
  intro q E _ hG _ i h ε hε
  obtain ⟨t,m,W,ht,hm,hW,heq⟩ := h ε hε
  have hd : 0 < (Module.finrank (base r) E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R:=base r) (M:=E)
  refine ⟨t*(Module.finrank (base r) E:ℝ),m,W,by positivity,hm,hW,?_⟩
  dsimp only at heq
  rw [flag_volume hr hζ,mark_volume hn hr hζ hi he hI hG,edge_volume (base_degree hr)] at heq
  exact heq.trans_eq (by ring)

end sums

def UniformInput : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {a : ℕ}, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*(a+1:ℕ)*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  ∀ [IsGalois ℚ E] [IsTotallyComplex E] [IsTotallyReal (base r)] [IsGalois (base r) E],
  Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E → Module.finrank (base r) E ≤ 12 →
  HeightFormula (a+1) (rootAt r q) (generator r q) → FlagHeights (rootAt r q) →
  ∀ (i : FinitePlace E → Fin 12) (hw : WedgeBound (a+1) i),
    (∀ v, projected (rootAt_sq q hr) (generator r q) (a+1) v (i v)) →
    FlagStable (realFrame i hw) hr → MarkedStable r q →
    let r₀ := integralRoot hr
    let flags := mixedFlag (a+1) r₀ (integralRoot_sq hr) (generator r q) i
    {v : FinPlace E | ¬(flags v).Null}.Finite →
    (∀ (x : Fin 2 → E), x 0 ≠ 0 → x 1 = x 0*generator r q →
      ∀ v, (flags v).Fits r₀ v x) →
    UniformBound ζ hr (a+1) i

theorem filteredOfUniform (h : UniformInput) : FilteredInput := by
  intro K _ _ _ _ a ha hs hb r ζ I z hr hζ hi he hI q E hG hC hR hdeg hk hk' hh hf i hw hp hfs hms r₀ flags hfin hfits
  let : IsGalois (base r) E := IsGalois.tower_top_of_isGalois ℚ (base r) E
  exact filteredOfUniformBound (by omega : 1 < a+1) hr hζ hi he hI i
    (h ha hs hb hr hζ hi he hI hdeg hk hk' hh hf i hw hp hfs hms hfin hfits)

theorem heightOfUniform (h : UniformInput) : HeightInput :=
  heightOfFiltered (filteredOfUniform h)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.flag_volume
#print axioms Erdos137.Relative.heightOfUniform
