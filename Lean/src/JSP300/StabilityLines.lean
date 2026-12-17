import JSP300.Stability

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Score Erdos364.Directions
noncomputable section
variable {K R : Type*} [Field K] [CommRing R] {r : R} {z I ζ : K} {n : ℕ}

def incident (f : R →+* K) (hr : r^2=3) (x y : K) (j : Fin 12) : Prop :=
  x*f (flag hr j.val).y - y*f (flag hr j.val).x = 0

private theorem scalar_row (f : R →+* K) (F : Flag R) {x y : K} (hne : x ≠ 0 ∨ y ≠ 0)
    (he : x*f F.y - y*f F.x = 0) :
    ∃ a : K, a ≠ 0 ∧ x = a*f F.x ∧ y = a*f F.y := by
  let a := x*f F.v-y*f F.u
  have hd : f F.x*f F.v - f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  have hx : x = a*f F.x := by unfold a; linear_combination -x*hd - f F.u*he
  have hy : y = a*f F.y := by unfold a; linear_combination -y*hd - f F.v*he
  refine ⟨a,?_,hx,hy⟩
  intro ha
  simp [hx,hy,ha] at hne

theorem unique_direction (f : R →+* K) (hr : r^2=3) (hζ : IsPrimitiveRoot ζ 12)
    (hz : ζ^2-f r*ζ+1=0) {x y : K} (hne : x ≠ 0 ∨ y ≠ 0)
    {j k : Fin 12} (hj : incident f hr x y j) (hk : incident f hr x y k) : j = k := by
  have hs (l : Fin 12) (hl : incident f hr x y l) :
      (ζ^l.val+1)*y - (ζ*ζ^l.val + (f r-ζ))*x = 0 ∧ ζ*x-y ≠ 0 := by
    let F := flag hr l.val
    obtain ⟨a,ha,hx,hy⟩ := scalar_row f F hne hl
    have h : Directions.wedge f r ζ (ζ^l.val) F = 0 := fits f hr hz l.val
    have h' := Directions.slope f hr hz F h
    rw [hx,hy]
    constructor
    · unfold Directions.wedge at h
      linear_combination a*h
    · rw [show ζ*(a*f F.x) - a*f F.y = a*(ζ*f F.x-f F.y) by ring]
      exact mul_ne_zero ha h'
  obtain ⟨h1,h2⟩ := hs j hj
  have h3 := (hs k hk).1
  apply Fin.ext
  apply hζ.pow_inj j.isLt k.isLt
  apply mul_right_cancel₀ h2
  linear_combination h3 - h1

open scoped Classical in
/-- Every line, including those not represented by any of the twelve
targets, receives at most the maximal target weight. -/
theorem any_line [NumberField K]
    (f : R →+* K) (hr : r^2 = 3) (hζ : IsPrimitiveRoot ζ 12)
    (hz : ζ^2-f r*ζ+1=0) {x y : K} (hne : x ≠ 0 ∨ y ≠ 0)
    {s : Finset (FinitePlace K)} {w : FinitePlace K → ℝ}
    (hpos : ∀ v ∈ s, 0 ≤ w v) (i : FinitePlace K → Fin 12) :
    rho s w i ≤ (∑ v ∈ s, w v)/2 -
      ∑ v ∈ s.filter (fun v => incident f hr x y (i v)), w v := by
  apply sub_le_sub_left
  by_cases hex : ∃ j, incident f hr x y j
  · obtain ⟨j,hj⟩ := hex
    apply le_trans _ (le_sup' (fun k => ∑ v ∈ s.filter (fun v => i v = k), w v)
      (mem_univ j))
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨hs,hv'⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hs,unique_direction f hr hζ hz hne hv' hj⟩
    · intro v hv _
      exact hpos v (mem_filter.mp hv).1
  · push Not at hex
    simp only [hex,filter_false,sum_empty]
    apply le_trans _ (le_sup' (fun k => ∑ v ∈ s.filter (fun v => i v = k), w v)
      (mem_univ (0 : Fin 12)))
    exact sum_nonneg (fun v hv => hpos v (mem_filter.mp hv).1)

end
end Erdos364.Stability
