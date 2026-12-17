import ScalarMetric
import Mathlib.Topology.Instances.Matrix

/- The level volumes of the approximating bases tend to one at
every complex place. There is no loss for repeated order values. -/
namespace Erdos137.Scalar
open NumberField Filter Topology Matrix Module
noncomputable section
variable {U I : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

def rowGram (x : I → U) : Matrix I I ℂ := Matrix.of (fun i j => inner ℂ (x i) (x j))

def logVol [Fintype I] [DecidableEq I] (x : I → U) := Real.log ‖(rowGram x).det‖/2

theorem gram_limit [Fintype I] [DecidableEq I] (u : I → U) (hu : Orthonormal ℂ u)
    (x : ℕ → I → U) (hx : ∀ i, Tendsto (fun k => x k i) atTop (𝓝 (u i))) :
    Tendsto (fun k => logVol (x k)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => rowGram (x k)) atTop (𝓝 (1 : Matrix I I ℂ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    have hh := (hx i).inner (𝕜 := ℂ) (hx j)
    rw [orthonormal_iff_ite.mp hu i j] at hh
    simpa [Matrix.one_apply,rowGram] using hh
  have hd : Tendsto (fun k => (rowGram (x k)).det) atTop (𝓝 1) := by
    have he : Continuous (fun M : Matrix I I ℂ => M.det) := continuous_id.matrix_det
    simpa [Function.comp_def] using (he.tendsto 1).comp ht
  simpa [logVol] using (hd.norm.log (by simp)).div_const (2 : ℝ)

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}

theorem metric_flags (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (π : InfinitePlace K → (Fin (n+1) → K) →+ U)
    (hπ : ∀ v c x, π v (c • x) = v.embedding c • π v x)
    (b : InfinitePlace K → Basis (Fin (n+1))ᵒᵈ ℂ U)
    (hb : ∀ v i, π v (rho n A i) = b v i) :
    ∃ R : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) K,
      (∀ k q, Monotone q → Adapted (rowLevel A q) q (R k)) ∧
      ∀ (v : InfinitePlace K) (q : Fin (n+1) → ℕ) m,
        Tendsto (fun k => logVol (fun i : {i // m ≤ q i} => π v (R k i.val))) atTop (𝓝 0) := by
  obtain ⟨R,u,hr,ho,ht⟩ := near_rows A ha π hπ b hb
  refine ⟨R,hr,?_⟩
  intro v q m
  exact gram_limit _ ((ho v).comp (fun i : {i // m ≤ q i} => i.val) Subtype.val_injective)
    _ (fun i => ht v i.val)

end
end Erdos137.Scalar
