import GeomSweepEval

/- Joint convergence of the affine responses, with the carrier,
   letter and incoming covariance all varying simultaneously. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Filter Topology Finset
variable {I α : Type} [Fintype I] {l : Filter α}

theorem limit_run {Y : α → Mat I} {Z : Mat I} {V : α → Vec I} {W : Vec I}
    (hY : Tendsto Y l (𝓝 Z)) (hV : Tendsto V l (𝓝 W)) :
    Tendsto (fun a => run (Y a) (V a)) l (𝓝 (run Z W)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun a => ∑ j, Y a i j * V a j) l (𝓝 (∑ j, Z i j * W j))
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY i) j).mul (tendsto_pi_nhds.mp hV j)

omit [Fintype I] in
theorem limit_bar {V : α → Vec I} {W : Vec I} (hV : Tendsto V l (𝓝 W)) :
    Tendsto (fun a => bar (V a)) l (𝓝 (bar W)) := by
  have hc : Continuous (bar : Vec I → Vec I) := by unfold bar; fun_prop
  exact (hc.tendsto W).comp hV

namespace Node
variable (N : Node I) {Z : Mat I} (hz : Strict Z)
  {Y : α → Mat I} {V H : α → Vec I} {W h : Vec I} {d : α → ℕ}

theorem solve_converges (hY : Tendsto Y l (𝓝 Z)) (hV : Tendsto V l (𝓝 W))
    (hy : ∀ a, Strict (Y a)) :
    Tendsto (fun a => N.solveJ (hy a) (V a)) l (𝓝 (N.solveJ hz W)) := by
  let p := N.solveJ hz W
  have hp : N.J Z p = W := apply_inv _ _ _
  have hJ : Continuous (fun M : Mat I => N.J M p) := by
    change Continuous (fun M : Mat I => fun i => p i + ∑ j, M i j * run N.C p j)
    fun_prop
  have hJ' : Tendsto (fun a => N.J (Y a) p) l (𝓝 W) := by
    simpa only [hp,Function.comp_def] using (hJ.tendsto Z).comp hY
  have he : Tendsto (fun a => size (V a - N.J (Y a) p)) l (𝓝 0) := by
    simpa only [sub_self,size_zero,Function.comp_def] using
      (continuous_size.tendsto (W-W)).comp (hV.sub hJ')
  obtain ⟨ρ,hρ,_,hc⟩ := N.strict.margin
  apply tendsto_pi_nhds.mpr
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos hε hρ))] with a ha
  have v := (N.solve_bound (hy a) hρ hc (V a - N.J (Y a) p)).trans_lt
    ((div_lt_iff₀ hρ).mpr ha)
  rw [map_sub,show N.solveJ (hy a) (N.J (Y a) p) = p from inv_apply _ _ _] at v
  rw [dist_eq_norm]
  exact (component_bound (N.solveJ (hy a) (V a) - p) i).trans_lt v

theorem reply_converges (hY : Tendsto Y l (𝓝 Z)) (hV : Tendsto V l (𝓝 W))
    (hH : Tendsto H l (𝓝 h)) (hd : Tendsto d l atTop) :
    Tendsto (fun a => N.reply (Y a) (V a) (H a) (d a)) l
      (𝓝 (bar h - run N.C (N.solveJ hz (W + h + run Z (bar h))))) :=
  (limit_bar hH).sub (limit_run tendsto_const_nhds
    (N.tendsto_iterate hz hY ((hV.add hH).add (limit_run hY (limit_bar hH))) hd))

theorem transfer_converges (hY : Tendsto Y l (𝓝 Z)) (hV : Tendsto V l (𝓝 W))
    (hH : Tendsto H l (𝓝 h)) (hd : Tendsto d l atTop) :
    Tendsto (fun a => N.transferAt (Y a) (V a) (H a) (d a)) l
      (𝓝 (N.solveJ hz (W + h + run Z (bar h)))) := by
  rw [N.transfer hz W h]
  exact (hV.add hH).add (limit_run hY (N.reply_converges hz hY hV hH hd))

end Node
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.solve_converges
#print axioms Erdos137.Relative.Hermite.Node.reply_converges
#print axioms Erdos137.Relative.Hermite.Node.transfer_converges
