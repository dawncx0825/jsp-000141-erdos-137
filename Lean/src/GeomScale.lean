import GeomGraph

namespace Erdos137.Relative
open Erdos137.Scalar Finset Real Filter Topology
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- The limit data required of a sequence of integral spanning
presentations of the graph metric. The frame weight is 1/Λ for
all embeddings and all rows. -/
structure GraphLimit (m : ℕ) (e Λ M : ℝ) (p : I → Profile) (a : ℕ → GraphScale I J) : Prop where
  gram_limit : Tendsto (fun k => (a k).G + (m+1)*(a k).H) atTop (𝓝 (gram m))
  scalar_limit : ∀ j, Tendsto (fun k => (a k).scalarG j + (a k).H) atTop (𝓝 0)
  flags_limit : Tendsto (fun k => (a k).flags) atTop (𝓝 (e*(index m*M)))
  coeff_limit : ∀ i, Tendsto (fun k => (a k).coeff i - (a k).H) atTop
    (𝓝 ((p i).B/e-log Λ))

theorem common_frame (m : ℕ) (e Λ D M V : ℝ) (T : Profile)
    (p : I → Profile) (f : J → Profile) (leaf : I → ℝ) (a : ℕ → GraphScale I J)
    (hr : (∑ i, (p i).R) = e*(m+1)*m*T.R + ∑ j, (f j).R)
    (hl : GraphLimit m e Λ M p a)
    (ht : ∀ᶠ k in atTop, GraphTests (V + ∑ j, (f j).C) (a k).flags (graphDet D p (a k))
      (graphBlocks m e T f (a k)) (∑ i, leaf i) (∑ i, (p i).C) (∑ i, (p i).R)) :
    V + (∑ j, (f j).C) ≤
      m*T.R*(e*(m+1)*m*T.B - e*gram m) +
      (∑ j, (f j).B*(f j).R/e) + e*(index m*M) +
        (∑ i, (p i).bill e (leaf i)) + (D + log Λ*∑ i, (p i).R) := by
  let b k := graphRenormalize m (a k)
  have hb : Tendsto (fun k => graphBlocks m e T f (b k)) atTop
      (𝓝 (m*T.R*(e*(m+1)*m*T.B-e*gram m) + ∑ j, (f j).B*(f j).R/e)) := by
    apply Tendsto.add
    · exact (tendsto_const_nhds.sub (hl.gram_limit.const_mul e)).const_mul _
    · apply tendsto_finsetSum
      intro j _
      have h := (hl.scalar_limit j).const_mul (f j).R
      rw [mul_zero] at h
      have hs := (tendsto_const_nhds (x:= (f j).B*(f j).R/e)).sub h
      rw [sub_zero] at hs
      exact hs
  have hd : Tendsto (fun k => graphDet D p (b k)) atTop
      (𝓝 (D - ∑ i, (p i).R*((p i).B/e-log Λ))) := by
    apply Tendsto.sub tendsto_const_nhds
    apply tendsto_finsetSum
    exact fun i _ => (hl.coeff_limit i).const_mul _
  have h := (((hb.add hd).add hl.flags_limit).add_const (∑ i, leaf i)).add_const
    (∑ i, (p i).C)
  refine le_trans (ge_of_tendsto h ?_) (le_of_eq ?_)
  · filter_upwards [ht] with k hk
    change _ ≤ graphBlocks m e T f (graphRenormalize m (a k)) +
      graphDet D p (graphRenormalize m (a k)) + _ + _ + _
    rw [← graph_cancel m e D T p f (a k) hr]
    exact (graph_rr hk).trans_eq (by ring)
  · simp only [Profile.bill,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul]
    have ht' : (∑ i, (p i).R*((p i).B/e)) = ∑ i, (p i).B*(p i).R/e :=
      sum_congr rfl fun i _ => by ring
    rw [ht']
    ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.common_frame
