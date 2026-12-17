import JSP300.CoverFieldDescent

namespace Erdos364.CoverField
open NumberField Stability Finset Real
noncomputable section
open scoped Classical

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  {u q : E} {r ζ z I : K} {n : ℕ}

theorem fibre_mass (v : FinitePlace E) (n : ℕ) (s : Finset (FinitePlace K))
    (h : ∀ w, below E w = v → w ∈ s) :
    ∑ w ∈ s with below E w = v, mass n w = mass n v := by
  have hd : (Module.finrank E K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  calc
    _ = ∑ w ∈ s with below E w = v,
        (localDegree E w : ℝ) / (Module.finrank E K : ℝ) * mass n v := by
      apply sum_congr rfl
      intro w hw
      rw [mass_below (E:=E),(mem_filter.mp hw).2]
    _ = _ := by
      rw [← sum_mul,← sum_div,← Nat.cast_sum,sum_localDegree_filter v s h,div_self hd,one_mul]

theorem descend_mass (s : Finset (FinitePlace K)) (t : Finset (FinitePlace E))
    (h : ∀ w, w ∈ s ↔ below E w ∈ t) (n : ℕ) :
    ∑ w ∈ s, mass n w = ∑ v ∈ t, mass n v := by
  rw [← sum_fiberwise_of_maps_to (g:=below E) (t:=t) (fun w hw => (h w).mp hw)]
  apply sum_congr rfl
  intro v hv
  exact fibre_mass v n s fun w hw => (h w).mpr (hw.symm ▸ hv)

theorem descended_stability (h : Triple n) (hl : 27.4 ≤ log n)
    (hζ : IsPrimitiveRoot ζ 12) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    {i : FinitePlace E → Fin 12} (hfit : Fitted z ζ n (fun w => i (below E w)))
    {w : FinitePlace E → ℝ}
    (hw : ∀ v ∈ active E n h.big, mass n v ≤ w v ∧ w v ≤ 2/√3*mass n v) :
    9.69 < rho (active E n h.big) w i := by
  apply lt_of_lt_of_le (numerical h.big hl).1
  apply sub_le_sub
  · exact div_le_div_of_nonneg_right (weight_bounds h hw).1 (by norm_num)
  apply sup'_le
  intro j _
  have hd := mass_direction h.big hζ hi he hfit j
  have hm := descend_mass ((active K n h.big).filter (fun w => i (below E w) = j))
    ((active E n h.big).filter (fun v => i v = j))
    (fun w => by rw [mem_filter,mem_filter,active_below (E:=E)]) n
  rw [hm] at hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2/√3))
  rw [mul_sum]
  exact sum_le_sum (fun v hv => (hw v (mem_filter.mp hv).1).2)

theorem projected_ready (h : Triple n) (hl : 27.4 ≤ log n)
    (hu : u^2 = 3) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    ∃ i : FinitePlace E → Fin 12, (∀ v, projected hu q n v (i v)) ∧
      Fitted z ζ n (fun w => i (below E w)) ∧
      (∑ v ∈ active E n h.big, weight n v) ≤ 2/√3*log n ∧
      9.69 < rho (active E n h.big) (weight n) i ∧
      earnings E n = Score.total n := by
  obtain ⟨i,hp,hf⟩ := projected_exists (by have := h.big; omega) hu hr hz hi he hur hq
  have hζ := Directions.primitive (by norm_num) (by norm_num) hr hz
  have hw := fun v (hv : v ∈ active E n h.big) => stable_weight h hv
  exact ⟨i,hp,hf,(weight_bounds h hw).2,descended_stability h hl hζ hi he hf hw,earnings_eq E h⟩

end
end Erdos364.CoverField
