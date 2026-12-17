import GeomMetric

namespace Erdos137.Relative
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open NumberField Real Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {r q ζ I z : K} {n : ℕ}

/-- Archimedean metric height with its full finite correction over s. -/
def metricHeight (ζ : K) (x y : point r q) (s : Finset (FinitePlace (point r q))) :=
  (∑ v : InfinitePlace (point r q), (v.mult:ℝ)*metricLog ζ v x y) / degree (point r q) -
    (∑ v ∈ s, delta v x y / degree (point r q))

theorem flag_delta {E : Type} [Field E] [NumberField E] {u : E}
    (hu : u^2=3) (i : Fin 12) (v : FinitePlace E) :
    delta v (embed hu (basis i).x) (embed hu (basis i).y) = 0 := by
  let : NormedField E := v.val.toNormedField
  let : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  let f := embed hu
  let b := basis i
  have hd : f b.x*f b.v-f b.y*f b.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,b.det,map_one]
  have he : max (v (f b.x)) (v (f b.y)) = 1 := by
    apply le_antisymm (max_le (small hu _) (small hu _))
    rw [← map_one v,← hd,sub_eq_add_neg]
    apply (FinitePlace.add_le v _ _).trans
    rw [map_neg_eq_map,map_mul,map_mul]
    exact max_le_max (mul_le_of_le_one_right (v.val.nonneg _) (small hu _))
      (mul_le_of_le_one_right (v.val.nonneg _) (small hu _))
  rw [delta,he,log_one,neg_zero]

theorem actual_flag_height (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0) (j : Fin 12)
    (s : Finset (FinitePlace (point r q))) :
    metricHeight ζ (embed (rootAt_sq q hr) (basis j).x) (embed (rootAt_sq q hr) (basis j).y) s =
      log 2/2 := by
  unfold metricHeight
  simp_rw [metric_flag hr hζ,flag_delta,zero_div]
  rw [sum_const_zero,sub_zero,mean_flagLog (rootAt_sq q hr)]

theorem mark_good (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) :
    let q := Orbit.coord r ζ z
    ∀ τ : Gal((point r q)/(base r)),
      form (rootAt r q) (mark τ) ≠ 0 ∧ IsIntegral ℤ (form (rootAt r q) (mark τ))⁻¹ := by
  intro q τ
  obtain ⟨hu,hint⟩ := generator_form hn hr hζ hi he
  rw [mark_form,← map_inv₀]
  exact ⟨(map_ne_zero τ.symm).mpr hu,hint.map τ.symm⟩

/-- Each selected mark has the same height with the actual metric.
All infinite places and the finite places carrying the form are included. -/
theorem actual_mark_height (hn : 1 < n) (hr : r^2=3) (hζ : ζ^2-r*ζ+1=0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    ∀ (τ : Gal((point r q)/(base r))) (s : Finset (FinitePlace (point r q))),
    places (form (rootAt r q) (mark τ)) (mark_good hn hr hζ hi he τ).1 ⊆ s →
      metricHeight ζ 1 (mark τ) s = Mixed.pointHeight n := by
  intro q τ s hs
  obtain ⟨hu,hint⟩ := mark_good hn hr hζ hi he τ
  have h1 : places (1 : point r q) one_ne_zero ⊆ s := by
    intro v hv
    exact ((mem_places.mp hv) (map_one v)).elim
  have ht := row_identity n (rootAt_sq q hr) hu hint one_ne_zero s h1 hs
  simp only [one_mul] at ht
  unfold metricHeight
  simp_rw [metric_mark hn hr hζ hi he hI]
  rw [ht]
  change rowMean n _ _ _ - (rowMean n _ _ _ - Mixed.pointHeight n) = _
  rw [sub_sub_cancel]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.actual_flag_height
#print axioms Erdos137.Relative.actual_mark_height
