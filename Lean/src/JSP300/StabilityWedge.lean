import JSP300.StabilityArch
namespace Erdos364.Stability
open Real NumberField Finset Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {z I t : K} {n : ℕ}

lemma scalar_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : y ≤ x + 1)
    (hl : exp (-2*h n) ≤ x) (hu : x ≤ exp (2*h n)) :
    log y ≤ log x/2 + splitHeight n + log 2/2 := by
  have heq : exp (2*h n) * exp (-2*h n) = 1 := by rw [← exp_add]; ring_nf; simp
  have h1 : x^2 + 1 ≤ x*(exp (2*h n) + exp (-2*h n)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),heq]
  have h2 : y^2 ≤ 2*x*(exp (2*h n)*(1+exp (-4*h n))) := by
    rw [mul_add (exp _),mul_one,← exp_add,show 2*h n + -4*h n = -2*h n by ring]
    nlinarith [sq_nonneg (x-1)]
  have h3 := log_le_log (by positivity) h2
  rw [log_pow, log_mul (by positivity) (by positivity),log_mul (by positivity) hx.ne',
    log_mul (exp_pos _).ne' (by positivity),log_exp] at h3
  unfold splitHeight
  push_cast at h3
  linarith

lemma arch_wedge (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    (ht : t^12 = 1) :
    arch (z-t) ≤ degree K * (splitHeight n + log 2/2) := by
  have hu : arch z = 0 := by
    rw [← product_log (cover_ne he) ∅]
    · simp
    · intro v hv
      exact False.elim (mem_places.mp hv (finite_cover v hi he).1)
  have hpoint (v : InfinitePlace K) :
      log (v (z-t)) ≤ log (v z)/2 + splitHeight n + log 2/2 := by
    have ht' : v (z-t) ≤ v z + 1 := by
      let : NormedField K := v.val.toNormedField
      have h : ‖t‖ = 1 := at_infinity v ht
      change ‖z-t‖ ≤ ‖z‖ + 1
      exact (norm_sub_le z t).trans (by rw [h])
    obtain ⟨hl,hu'⟩ := modulus v hn hi he
    exact scalar_log (InfinitePlace.pos_iff.mpr (cover_ne he))
      (InfinitePlace.pos_iff.mpr (wedge_ne hn hi he ht)) ht' hl hu'
  calc
    _ ≤ ∑ v : InfinitePlace K, ((v.mult:ℝ)*log (v z) / 2 +
        (v.mult:ℝ)*(splitHeight n + log 2/2)) := by
      apply Finset.sum_le_sum
      intro v _
      linarith only [mul_le_mul_of_nonneg_left (hpoint v) (Nat.cast_nonneg v.mult)]
    _ = _ := by
      rw [sum_add_distrib,← sum_div,← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
      unfold arch at hu
      rw [hu,zero_div,zero_add,degree]

/-- The weight budget in the direction t is bounded via the product
formula on z−t in the full splitting field. -/
theorem wedge (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    (ht : t^12 = 1) {s : Finset (FinitePlace K)} {c : FinitePlace K → ℝ}
    (hlocal : ∀ v ∈ s, c v ≤ -log (v (z-t))) :
    ∑ v ∈ s, c v ≤ degree K * (splitHeight n + log 2/2) := by
  have hnorm (v : FinitePlace K) : v (z-t) ≤ 1 := by
    let : NormedField K := v.val.toNormedField
    have h1 : v (-t) = 1 := by
      have h : ‖t‖ = 1 := finite_unit v ht
      change ‖-t‖ = 1
      rw [norm_neg,h]
    rw [sub_eq_add_neg]
    exact (v.add_le _ _).trans (by rw [(finite_cover v hi he).1,h1,max_self])
  exact (sum_le_sum hlocal).trans ((product_le (wedge_ne hn hi he ht) s hnorm).trans
    (arch_wedge hn hi he ht))

end
end Erdos364.Stability
