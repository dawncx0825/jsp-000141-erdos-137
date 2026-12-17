import GeomNodeStability
import GeomNodeMargin
namespace Erdos137.Relative.Hermite
open Filter Finset Topology
noncomputable section
variable {I α : Type} [Fintype I] {l : Filter α} {Z : Mat I} {W : Vec I}
   {Y : α → Mat I} {V : α → Vec I} {ε : ℝ}

theorem run_near (hy : Tendsto Y l (𝓝 Z)) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ x, size (run (Y a) x - run Z x) ≤ ε * size x := by
  let g := fun M : Mat I => ∑ i, ∑ j, ‖M i j - Z i j‖ ^ 2
  have hc : Continuous g := by unfold g; fun_prop
  have hh : g Z < ε ^ 2 := by simpa [g] using pow_pos he 2
  filter_upwards [((hc.tendsto Z).comp hy).eventually (gt_mem_nhds hh)] with a ha
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg he.le (size_nonneg _))
  rw [mul_pow,size_sq,size_sq,energy,energy,dot_bar,dot_bar]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show g (Y a) < ε^2 from ha).le
    (sum_nonneg fun _ _ => sq_nonneg _))
  unfold g
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖Y a i j - Z i j‖) (fun j => ‖x j‖))
  change ‖(∑ j, Y a i j * x j) - ∑ j, Z i j * x j‖ ^ 2 ≤ _
  rw [← sum_sub_distrib]
  simp only [← sub_mul,← norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _

theorem Strict.eventually_strict (hz : Strict Z) (hy : Tendsto Y l (𝓝 Z)) :
    ∀ᶠ a in l, Strict (Y a) := by
  obtain ⟨ρ,hρ,_,hm⟩ := hz.margin
  filter_upwards [run_near hy (half_pos hρ)] with a ha
  exact (hm.perturb le_rfl ha).strict (half_pos hρ)

theorem Strict.eventually_Q (hz : Strict Z) (hs : Sym Z)
    (hy : Tendsto Y l (𝓝 Z)) (hv : Tendsto V l (𝓝 W)) (he : 0 < ε) :
    ∀ᶠ a in l, ∃ h : Strict (Y a), Q (Y a) h (V a) ≤ Q Z hz W + ε := by
  obtain ⟨ρ,hρ,_,hm⟩ := hz.margin
  let R := (size W + ρ/2) / (ρ/2)
  have hR : 0 < R := div_pos (add_pos_of_nonneg_of_pos (size_nonneg _) (half_pos hρ)) (half_pos hρ)
  let η := min (ρ/2) (ε / R / (R+2))
  have hη : 0 < η := by unfold η; positivity
  have hw : Tendsto (fun a => size (V a - W)) l (𝓝 0) := by
    simpa only [sub_self,size_zero,Function.comp_def] using
      (continuous_size.tendsto (W-W)).comp (hv.sub (tendsto_const_nhds (x:=W)))
  filter_upwards [run_near hy hη,hw.eventually (gt_mem_nhds hη)] with a ha hv'
  have hsml : η ≤ ρ/2 := min_le_left _ _
  have hR' : size W + η ≤ ρ/2 * R := by
    rw [show ρ/2 * R = size W + ρ/2 from mul_div_cancel₀ _ (half_pos hρ).ne']
    exact add_le_add le_rfl hsml
  obtain ⟨h,u⟩ := hm.approx hρ hz hs hη.le hsml (show size (V a - W) < η from hv').le ha hR'
  have hh : η * (R+2) * R ≤ ε :=
    (le_div_iff₀ hR).mp ((le_div_iff₀ (by positivity : 0 < R + 2)).mp (min_le_right _ _))
  rw [mul_right_comm] at hh
  exact ⟨h,u.trans (add_le_add le_rfl hh)⟩

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Strict.eventually_strict
#print axioms Erdos137.Relative.Hermite.Strict.eventually_Q
