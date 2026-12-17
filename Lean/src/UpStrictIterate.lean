import GeomNodeIteration
import UpStrictQ
namespace Erdos137.Relative.Hermite.Node
open Finset Filter Topology
noncomputable section
variable {I α : Type} [Fintype I] {l : Filter α} (N : Node I)
    {Z : Mat I} {W : Vec I} (hz : Strict Z)
    {Y : α → Mat I} {V : α → Vec I} {d : α → ℕ}

theorem component_bound (x : Vec I) (i : I) : ‖x i‖ ≤ size x := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [size_sq,energy,dot_bar]
  exact single_le_sum (f:=fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem tendsto_iterate (hy : Tendsto Y l (𝓝 Z)) (hv : Tendsto V l (𝓝 W))
    (hd : Tendsto d l atTop) :
    Tendsto (fun i => N.iterate (Y i) (V i) (d i)) l (𝓝 (N.solveJ hz W)) := by
  let p := N.solveJ hz W
  have hp : N.J Z p = W := apply_inv _ _ _
  have hJ : Continuous (fun M : Mat I => N.J M p) := by
    change Continuous (fun M : Mat I => fun i => p i + ∑ j, M i j * run N.C p j)
    fun_prop
  have hJ' : Tendsto (fun a => N.J (Y a) p) l (𝓝 W) := by
    simpa only [hp,Function.comp_def] using (hJ.tendsto Z).comp hy
  have he : Tendsto (fun a => size (V a - N.J (Y a) p)) l (𝓝 0) := by
    simpa only [sub_self,size_zero,Function.comp_def] using
      (continuous_size.tendsto (W-W)).comp (hv.sub hJ')
  have hb := ((continuous_size.tendsto W).comp hv).eventually (gt_mem_nhds (lt_add_one (size W)))
  obtain ⟨ρ,hρ,_,hc⟩ := N.strict.margin
  apply tendsto_pi_nhds.mpr
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz.eventually_strict hy,hb,
    hd.eventually (N.uniform_inverse (size W+1) (half_pos hε)),
    he.eventually (gt_mem_nhds (mul_pos (half_pos hε) hρ))] with a ha h₁ h₂ h₃
  have u := h₂ _ ha _ (show size (V a) < size W+1 from h₁).le
  have v := (N.solve_bound ha hρ hc (V a - N.J (Y a) p)).trans_lt
    ((div_lt_iff₀ hρ).mpr h₃)
  rw [map_sub,show N.solveJ ha (N.J (Y a) p) = p from inv_apply _ _ _] at v
  rw [dist_eq_norm]
  refine (component_bound (N.iterate (Y a) (V a) (d a) - p) i).trans_lt ?_
  have hs := size_add (N.iterate (Y a) (V a) (d a) - N.solveJ ha (V a))
    (N.solveJ ha (V a) - p)
  rw [sub_add_sub_cancel] at hs
  exact hs.trans_lt ((add_lt_add u v).trans_eq (add_halves _))

end
end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.tendsto_iterate
