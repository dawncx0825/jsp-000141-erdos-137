import ScalarMoments

/- Algebraic part of S §§9.1, 10.2–10.3 for one selected embedding
of a quadratic base. Here d is the relative degree and e = 2d. -/
namespace Erdos137.Scalar
open Finset Real
noncomputable section

/-- The layer contribution from the embedding matrix and the change of
parameter. Both terms use the difference of the two local differents. -/
theorem layer_sum (q : ℕ) (δ : ℝ) :
    ∑ j ∈ range q, (δ/2 + (j:ℝ)*δ) = δ/2*(q:ℝ)^2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

/-- At the selected embedding the same shift applies to the pivot
volume and to the unhalved scalar contact. -/
theorem gain_transfer (d V C δE δF R₂ : ℝ) (hd : 0 < d) :
    let Δ := (δE-δF)/2*R₂
    (d*(V+Δ)-d*(C+Δ)/2-δE/4*(d*R₂))/(2*d) =
      (V-C/2-δF/4*R₂)/2 := by
  dsimp only
  rw [div_eq_iff (by positivity : 2*d ≠ 0)]
  ring

/-- Costs over E for one selected half of the automorphisms.
The term U adjusts a primitive representative. T₂ denotes ∫t². -/
theorem volume_transfer (n : ℕ) (d V C U C₀ δE δF R₂ T₂ : ℝ) :
    let Δ := (δE-δF)/2*R₂
    let VE := d*(V+Δ)
    let CE := d*(C+Δ)
    let meanC := 2*d*(C₀+δE/2*(n^2*T₂))
    let Q₂ := 2*d*(n+1)*n^2*T₂+d*index n*R₂/2
    index n*(VE+U-CE/2) + (n+1)*meanC - δE/2*Q₂ =
      d*index n*(V-C/2-δF/4*R₂) + index n*U + 2*d*(n+1)*C₀ := by
  dsimp only
  ring

/-- Finite sum version of the monomial pivot identity. The total z
is the unhalved unordered contact. Bringing the mean orders up from
na/2 to nt gives the final scalar contact minus the initial contact. -/
theorem lifted_pivots {ι : Type*} (n : ℕ) (s : Finset ι)
    (w x z : ι → ℝ) (T : ℝ) :
    let C := ∑ j ∈ s, w j*z j
    let V := ∑ j ∈ s, w j*x j
    (∑ j ∈ s, w j*(∑ i ∈ range (n+1),
        (i:ℝ)*(i*x j+(n-i:ℝ)*(z j-x j)))) +
      (n+1)*(T-(n/2:ℝ)^2*C) =
      index n*(V-C/2)+(n+1)*T := by
  dsimp only
  simp_rw [pivot_step]
  have hf (j : ι) :
      w j*(index n*(x j-z j/2)+((n:ℝ)+1)*(n/2:ℝ)^2*z j) =
      index n*(w j*x j) + (((n:ℝ)+1)*(n/2:ℝ)^2-index n/2)*(w j*z j) := by ring
  simp_rw [hf]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  ring

/-- The scalar block and the symmetrized block share the same trace
profile. This bound is uniform in the positive symmetric degree. -/
theorem trace_error (n : ℕ) (hn : 0 < n) (ε W : ℝ) (hε : 0 < ε) (hW : W ≤ ε) :
    ((n:ℝ)+1)*n^2*W ≤ 6*index n*ε := by
  exact (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ ((n:ℝ)+1)*n^2)).trans
    (mul_le_mul_of_nonneg_right (trace_lt hn).le hε.le)

/-- Elimination of the enlargement degree, the symmetric degree, the
trace energy and the approximation error from the filtered comparison.
V, C and S are the weighted local totals. D is the mean base different,
R₂ the squared order mass and A the unsigned-reflection archimedean form. -/
theorem scalar_master (V C S D R R₂ H A : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (d : ℝ) (n : ℕ) (W : ℝ),
      0 < d ∧ 0 < n ∧ W ≤ ε ∧
        d*index n*(V-C/2-D/4*R₂-2*S) ≤
          index n*d*R*H + index n/2*d*A +
            2*d*(n+1)*n^2*W + ε*(2*d)*index n) :
    V-2*S ≤ R*H+A/2+C/2+D/4*R₂ := by
  by_contra! hne
  let ε := (V-2*S-(R*H+A/2+C/2+D/4*R₂))/15
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨d,n,W,hd,hn,hW,hb⟩ := h ε hε
  have ht := trace_error n hn ε W hε hW
  have hl : V-2*S ≤ R*H+A/2+C/2+D/4*R₂ + 14*ε := by
    apply le_of_mul_le_mul_left _ (mul_pos hd (index_pos hn))
    linear_combination hb + (2*d)*ht
  unfold ε at hl
  linarith

theorem quadratic_master (V C S R R₂ H A : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (d : ℝ) (n : ℕ) (W : ℝ),
      0 < d ∧ 0 < n ∧ W ≤ ε ∧
        d*index n*(V-C/2-(log 12/2)/4*R₂-2*S) ≤
          index n*d*R*H + index n/2*d*A +
            2*d*(n+1)*n^2*W + ε*(2*d)*index n) :
    V-2*S ≤ R*H+A/2+C/2+log 12/8*R₂ := by
  linarith only [scalar_master V C S (log 12/2) R R₂ H A h]

end
end Erdos137.Scalar
