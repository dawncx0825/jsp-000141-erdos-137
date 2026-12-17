import UpStrictQ
open Topology Filter

/- Quantitative control of approximate parameters. Symmetry is
   needed only for the reference matrix in the difference identity. -/
noncomputable section
namespace Erdos137.Relative.Hermite
variable {I : Type} [Fintype I] {Z Y : Mat I} {W V : Vec I}

variable {ρ ε R : ℝ}

theorem Q_abs_approx (hz : Strict Z) (hs : Sym Z) (hy : Strict Y)
    (hε : 0 ≤ ε) (hw : size (V-W) ≤ ε)
    (h : ∀ x, size (run Y x - run Z x) ≤ ε * size x)
    (hu : size (solution Y hy V) ≤ R) (hv : size (solution Z hz W) ≤ R) :
    |Q Y hy V - Q Z hz W| ≤ ε * R * (R + 2) := by
  let u := solution Y hy V
  let v := solution Z hz W
  have e₁ (x : Vec I) (hx : size x ≤ R) : |dot (bar x) (V-W)| ≤ R * ε := by
    refine (dot_bound ..).trans ?_
    rw [size_bar]
    exact mul_le_mul hx hw (size_nonneg _) ((size_nonneg _).trans hx)
  have e₂ : |dot (bar v) (run Y (bar u) - run Z (bar u))| ≤ R * (ε * R) := by
    refine (dot_bound ..).trans ?_
    rw [size_bar]
    apply mul_le_mul hv _ (size_nonneg _) ((size_nonneg _).trans hv)
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hε)
    rw [size_bar]
    exact hu
  have he := Q_difference hz hs hy (sol_eq hz W) (sol_eq hy V)
  dsimp only [u,v] at e₂
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) e₂).trans ?_)
  exact (add_le_add (add_le_add (e₁ _ hu) (e₁ _ hv)) le_rfl).trans_eq (by ring)

theorem Margin.abs_approx (hm : Margin Z ρ) (hρ : 0 < ρ) (hz : Strict Z) (hs : Sym Z)
    (hε : 0 ≤ ε) (hsml : ε ≤ ρ/2) (hw : size (V-W) ≤ ε)
    (h : ∀ x, size (run Y x - run Z x) ≤ ε * size x)
    (hR : size W + ε ≤ ρ/2 * R) :
    ∃ hy : Strict Y, |Q Y hy V - Q Z hz W| ≤ ε * R * (R + 2) := by
  have hy := hm.perturb hsml h
  have hyp := hy.strict (half_pos hρ)
  refine ⟨hyp, Q_abs_approx hz hs hyp hε hw h ?_ ?_⟩
  · apply le_of_mul_le_mul_left _ (half_pos hρ)
    have he := size_add (V-W) W
    rw [sub_add_cancel] at he
    linarith only [he, hy.solution_bound hyp V, hw, hR]
  · apply le_of_mul_le_mul_left _ (half_pos hρ)
    linarith only [hm.solution_bound hz W, hε, hR, size_nonneg W]

variable {α : Type} {l : Filter α}
   {Y₁ : α → Mat I} {V₁ : α → Vec I} 

theorem Strict.tendsto_Q (hz : Strict Z) (hs : Sym Z)
    (hy : Tendsto Y₁ l (𝓝 Z)) (hv : Tendsto V₁ l (𝓝 W)) (hY : ∀ a, Strict (Y₁ a)) :
    Tendsto (fun a => Q (Y₁ a) (hY a) (V₁ a)) l (𝓝 (Q Z hz W)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨ρ,hρ,_,hm⟩ := hz.margin
  let R := (size W + ρ/2) / (ρ/2)
  have hR : 0 < R := div_pos (add_pos_of_nonneg_of_pos (size_nonneg _) (half_pos hρ)) (half_pos hρ)
  let η := min (ρ/2) ((ε/2) / R / (R+2))
  have hη : 0 < η := by unfold η; positivity
  have hw : Tendsto (fun a => size (V₁ a - W)) l (𝓝 0) := by
    simpa only [sub_self,size_zero,Function.comp_def] using
      (continuous_size.tendsto (W-W)).comp (hv.sub (tendsto_const_nhds (x:=W)))
  filter_upwards [run_near hy hη,hw.eventually (gt_mem_nhds hη)] with a ha hv'
  have hsml : η ≤ ρ/2 := min_le_left _ _
  have hR' : size W + η ≤ ρ/2 * R := by
    rw [show ρ/2 * R = size W + ρ/2 from mul_div_cancel₀ _ (half_pos hρ).ne']
    exact add_le_add le_rfl hsml
  obtain ⟨h,u⟩ := hm.abs_approx hρ hz hs hη.le hsml (show size (V₁ a - W) < η from hv').le ha hR'
  have hh : η * (R+2) * R ≤ ε/2 :=
    (le_div_iff₀ hR).mp ((le_div_iff₀ (by positivity : 0 < R + 2)).mp (min_le_right _ _))
  rw [mul_right_comm] at hh
  rw [Real.dist_eq]
  exact u.trans_lt (hh.trans_lt (half_lt_self he))

end Erdos137.Relative.Hermite

#print axioms Erdos137.Relative.Hermite.Strict.tendsto_Q

