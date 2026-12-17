import GeomWeights
import GeomLift

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Stability Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Real
open scoped Classical
noncomputable section

variable {E L K : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  [Field K] [NumberField K] {r q : K}

theorem delta_weight (v : FinitePlace E) (x y : E) :
    measure v * log (max ((place v).abv x) ((place v).abv y)) =
      -(delta v x y / degree E) := by
  have he : max (v x) (v y) = (max ((place v).abv x) ((place v).abv y)) ^ (place v).deg := by
    have hh (a : E) : v a = (place v).abv a ^ (place v).deg := by
      rw [FinPlace.abv_pow_deg,place_mathlib]
    rw [hh x,hh y]
    rcases le_total ((place v).abv x) ((place v).abv y) with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ ((place v).abv.nonneg _) h _)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ ((place v).abv.nonneg _) h _)]
  rw [delta,he,log_pow]
  change ((place v).deg:ℝ) / degree E * _ = _
  ring

/-- The archimedean metric of a row defined downstairs is pulled back
along each extension of a place. Finite corrections use the actual
absolute values on the extended coordinates. -/
def upHeight (j : E →+* L) (row : InfinitePlace E → ℝ) (s : Finset (FinitePlace E))
    (x y : L) : ℝ :=
  (∑ v : InfinitePlace E, ∑ w : Place.Above j (.inf v), w.val.weight*row v) +
    ∑ v ∈ s, ∑ w : FinPlace.Above j (place v),
      w.val.place.weight * log (max (w.val.abv x) (w.val.abv y))

theorem up_height (ζ : K) (j : point r q →+* L) (s : Finset (FinitePlace (point r q)))
    (x y : point r q) :
    upHeight j (fun v => metricLog ζ v x y) s (j x) (j y) = metricHeight ζ x y s := by
  unfold upHeight metricHeight
  rw [sum_div,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro v _
    rw [← sum_mul,Place.sum_weight_above]
    change (v.mult:ℝ)/degree (point r q) * _ = _
    ring
  · apply sum_congr rfl
    intro v _
    rw [← delta_weight,measure,← Place.sum_weight_above j (place v).place,
      ← (FinPlace.aboveEquiv j (place v)).sum_comp,sum_mul]
    apply sum_congr rfl
    intro w _
    rw [← FinPlace.abv_comap,← FinPlace.abv_comap,w.property]
    rfl

section marks
variable [Algebra (base r) L] [Algebra (point r q) L] [IsScalarTower (base r) (point r q) L]
  [IsGalois (base r) (point r q)] [IsGalois (base r) L]

def upMark (q ζ : K) [Algebra (point r q) L] [IsScalarTower (base r) (point r q) L]
    [IsGalois (base r) (point r q)] (g : Gal(L/(base r))) :=
  let τ := AlgEquiv.restrictNormalHom (point r q) g
  upHeight (algebraMap (point r q) L) (fun v => metricLog ζ v 1 (mark τ)) (markSet τ)
    1 (g.symm (algebraMap (point r q) L (generator r q)))

omit [IsGalois (base r) L] in
theorem up_mark (ζ : K) (g : Gal(L/(base r))) :
    upMark q ζ g = markHeight ζ (AlgEquiv.restrictNormalHom (point r q) g) := by
  unfold upMark markHeight
  dsimp only
  rw [lifted_mark]
  simpa only [map_one,mark] using up_height ζ (algebraMap (point r q) L)
    (markSet (AlgEquiv.restrictNormalHom (point r q) g)) 1
      (mark (AlgEquiv.restrictNormalHom (point r q) g))

theorem up_volume (ζ : K) :
    (∑ g : Gal(L/(base r)), (79/50)*upMark q ζ g) =
      (Module.finrank (point r q) L:ℝ) * markVolume r ζ q := by
  simp_rw [up_mark]
  exact lifted_sum (L:=L) (fun τ : Gal((point r q)/(base r)) => (79/50)*markHeight ζ τ)

end marks
end
end Erdos137.Relative
#print axioms Erdos137.Relative.up_height
#print axioms Erdos137.Relative.up_volume
