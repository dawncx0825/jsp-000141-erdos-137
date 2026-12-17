import GeomHeights

namespace Erdos137.Relative
open NumberField Real Finset
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section

section edge

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsTotallyReal F] [IsTotallyComplex E] [IsGalois F E]

def edgeCharge (c : Gal(E/F)) : ℝ :=
  (∑ _g : Gal(E/F), sameCharge) + (∑ _g ∈ leaders c, pairCharge)

def atConj (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F E] [IsGalois F E] (v : InfinitePlace E) :=
  (selected_conjugation F v.embedding).exists.choose

/-- An average over actual infinite places of all the selected
single-mark and unordered conjugate-pair charges. -/
def edgeVolume (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsTotallyReal F] [IsGalois F E] : ℝ :=
  (∑ v : InfinitePlace E, (v.mult:ℝ)*edgeCharge (atConj F v)) / Module.finrank ℚ E

theorem edge_evaluation (hF : Module.finrank ℚ F = 2) (v : InfinitePlace E) :
    edgeCharge (atConj F v) = (Module.finrank F E:ℝ)*Mixed.archIntegral := by
  have hc : ComplexEmbedding.IsConj v.embedding (atConj F v) :=
    (selected_conjugation F v.embedding).exists.choose_spec
  have h := arch_selected hF hc
  rw [div_eq_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'),
    ← Module.finrank_mul_finrank ℚ F E,hF] at h
  rw [Mixed.archIntegral_eq,edgeCharge,h]
  push_cast
  ring

theorem edge_volume (hF : Module.finrank ℚ F = 2) :
    edgeVolume F E = (Module.finrank F E:ℝ)*Mixed.archIntegral := by
  unfold edgeVolume
  simp_rw [edge_evaluation hF]
  rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,
    div_eq_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'),mul_comm]

end edge

variable {K : Type} [Field K] [NumberField K] {r q ζ I z : K} {n : ℕ}

def markSet (τ : Gal((point r q)/(base r))) : Finset (FinitePlace (point r q)) :=
  if hu : form (rootAt r q) (mark τ) ≠ 0 then places (form (rootAt r q) (mark τ)) hu else ∅

def markHeight (ζ : K) (τ : Gal((point r q)/(base r))) :=
  metricHeight ζ 1 (mark τ) (markSet τ)

def markVolume (r ζ q : K) :=
  ∑ τ : Gal((point r q)/(base r)), (79/50)*markHeight ζ τ

theorem mark_height (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    ∀ τ : Gal((point r q)/(base r)), markHeight ζ τ = Mixed.pointHeight n := by
  intro q τ
  apply actual_mark_height hn hr hζ hi he hI τ
  rw [markSet,dite_eq_left (mark_good hn hr hζ hi he τ).1]

theorem mark_volume (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    IsGalois (base r) (point r q) → markVolume r ζ q =
      (Module.finrank (base r) (point r q):ℝ)*(79/50)*Mixed.pointHeight n := by
  intro q hg
  unfold markVolume
  simp_rw [mark_height hn hr hζ hi he hI]
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    mul_assoc]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.mark_volume
#print axioms Erdos137.Relative.edge_volume
