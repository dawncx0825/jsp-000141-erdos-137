import GeomMatrixStage

/-! S §A5 empirical product formula for two-state deformations.
The torus estimate is on each coefficient, so T.dim uses the
ordinary ℓ¹ cardinality bound. No regularity in the phase is needed. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A K X : Type} [Field A] [Field K] [NumberField K] [Fintype X]
  {T : Trial A ν X} {i : K →+* A} {S : Gauss.System i} {w : ν → ℝ} {t q : ℝ}
  [Nonempty X] [Finite ν] [Costs] [IsTotallyComplex K]
  [CharZero A] [Algebra.IsAlgebraic ℚ A]

def MatrixShift.price {v : InfinitePlace K} (g : MatrixShift S T w t q v)
    (ε : ℝ) :=
  let c := T.price S.arena S.cold w - ε
  t*((1+ε)*g.M v.embedding+T.dim+ε*g.Z) +
    ((Coupled.cover S.cold T g.C).cost T.env-c) +
    q*(T.price S.arena S.cold g.w₂-c)

set_option maxHeartbeats 1200000 in
theorem matrix_empirical (hS : Core S) (W : Finset (FinPlace K)) (ht : 0 < t) (hq : 0 ≤ q)
    (g : ∀ v : InfinitePlace K, MatrixShift S T w t q v) :
    (∑ v ∈ W, v.place.weight * S.mean v t (S.loss T w)) ≤
      𝔼 σ : K →+* ℂ, (g (InfinitePlace.mk σ)).price 0 := by
  obtain ⟨R,hR⟩ := T.env.rows_exists
  have hi (ε : ℝ) (he : 0 < ε) :
      (∑ v ∈ W, v.place.weight * S.mean v t (fun ω =>
        T.price S.arena S.cold w - ε - T.price S.arena (S.lab ω) w)) ≤
      𝔼 σ : K →+* ℂ, (g (InfinitePlace.mk σ)).price ε := by
    have h := matrix_stage hS R W ht hq g he
    simp only [Mean.sub,Mean.const,Finset.expect] at h ⊢
    refine le_of_tendsto_of_tendsto ?_ ?_ h
    · exact tendsto_finsetSum _ fun v _ =>
        (((T.tendsto_stage _ hR.symm _ _).sub_const ε).sub
          (hS.tendsto_stage T hR.symm _ v _)).const_mul _
    · refine (tendsto_finsetSum _ fun σ _ => ?_).const_smul _
      let u := g (InfinitePlace.mk σ)
      have hc := (T.tendsto_stage S.arena hR.symm S.cold w).sub_const ε
      have hh : Tendsto (fun r => ((Coupled.cover S.cold T u.C).backed R r).ord - r*R.base)
          atTop (𝓝 ((Coupled.cover S.cold T u.C).cost T.env)) := by
        rw [← hR]
        exact Costs.tendsto_cost R (Coupled.cover_sep S.cold u.C)
      exact (tendsto_const_nhds.add (hh.sub hc)).add
        (((T.tendsto_stage S.arena hR.symm S.cold u.w₂).sub hc).const_mul q)
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑ v ∈ W, v.place.weight * S.mean v t (fun ω =>
        T.price S.arena S.cold w - ε - T.price S.arena (S.lab ω) w)) ≤
      𝔼 σ : K →+* ℂ, (g (InfinitePlace.mk σ)).price ε :=
    eventually_nhdsWithin_of_forall hi
  unfold Gauss.System.loss Gauss.System.coldPrice
  simp only [Mean.sub,Mean.const,Finset.expect] at h ⊢
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · refine tendsto_finsetSum _ fun v _ => ?_
    simpa only [sub_zero] using (((h0.const_sub (T.price S.arena S.cold w)).sub_const
      (S.mean v t (fun ω => T.price S.arena (S.lab ω) w))).const_mul v.place.weight)
  · refine (tendsto_finsetSum _ fun σ _ => ?_).const_smul _
    exact (show Continuous (fun ε => (g (InfinitePlace.mk σ)).price ε) by
      unfold MatrixShift.price; fun_prop).continuousAt.continuousWithinAt

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.matrix_empirical
