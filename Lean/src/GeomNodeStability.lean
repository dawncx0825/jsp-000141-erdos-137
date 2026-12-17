import GeomNodeNorm

/- Quantitative control of approximate parameters. Symmetry is
   needed only for the reference matrix in the difference identity. -/
noncomputable section
namespace Erdos137.Relative.Hermite
variable {I : Type} [Fintype I] {Z Y : Mat I} {W V : Vec I}

theorem Q_difference (hz : Strict Z) (hs : Sym Z) (hy : Strict Y)
    {u v : Vec I} (hv : W = v + run Z (bar v)) (hu : V = u + run Y (bar u)) :
    Q Y hy V - Q Z hz W = dot (bar u) (V-W) + dot (bar v) (V-W) -
      dot (bar v) (run Y (bar u) - run Z (bar u)) := by
  rw [Q_eq hz hv, Q_eq hy hu, hv, hu]
  simp only [dot_sub_r, dot_add_r]
  rw [run_sym hs (bar u), dot_symm (run Z (bar u)), bar_dot u v, dot_symm u (bar v)]
  ring

variable {ρ ε R : ℝ}

theorem Q_approx (hz : Strict Z) (hs : Sym Z) (hy : Strict Y)
    (hε : 0 ≤ ε) (hw : size (V-W) ≤ ε)
    (h : ∀ x, size (run Y x - run Z x) ≤ ε * size x)
    (hu : size (solution Y hy V) ≤ R) (hv : size (solution Z hz W) ≤ R) :
    Q Y hy V ≤ Q Z hz W + ε * R * (R + 2) := by
  let u := solution Y hy V
  let v := solution Z hz W
  have e₁ (x : Vec I) (hx : size x ≤ R) : dot (bar x) (V-W) ≤ R * ε := by
    refine (le_abs_self _).trans ((dot_bound ..).trans ?_)
    rw [size_bar]
    exact mul_le_mul hx hw (size_nonneg _) ((size_nonneg _).trans hx)
  have e₂ : -dot (bar v) (run Y (bar u) - run Z (bar u)) ≤ R * (ε * R) := by
    refine (neg_le_abs _).trans ((dot_bound ..).trans ?_)
    rw [size_bar]
    apply mul_le_mul hv _ (size_nonneg _) ((size_nonneg _).trans hv)
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hε)
    rw [size_bar]
    exact hu
  have he := Q_difference hz hs hy (sol_eq hz W) (sol_eq hy V)
  dsimp only [u,v] at e₂
  linarith only [he, e₁ _ hu, e₁ _ hv, e₂]

theorem Margin.approx (hm : Margin Z ρ) (hρ : 0 < ρ) (hz : Strict Z) (hs : Sym Z)
    (hε : 0 ≤ ε) (hsml : ε ≤ ρ/2) (hw : size (V-W) ≤ ε)
    (h : ∀ x, size (run Y x - run Z x) ≤ ε * size x)
    (hR : size W + ε ≤ ρ/2 * R) :
    ∃ hy : Strict Y, Q Y hy V ≤ Q Z hz W + ε * R * (R + 2) := by
  have hy := hm.perturb hsml h
  have hyp := hy.strict (half_pos hρ)
  refine ⟨hyp, Q_approx hz hs hyp hε hw h ?_ ?_⟩
  · apply le_of_mul_le_mul_left _ (half_pos hρ)
    have he := size_add (V-W) W
    rw [sub_add_cancel] at he
    linarith only [he, hy.solution_bound hyp V, hw, hR]
  · apply le_of_mul_le_mul_left _ (half_pos hρ)
    linarith only [hm.solution_bound hz W, hε, hR, size_nonneg W]

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Margin.approx
