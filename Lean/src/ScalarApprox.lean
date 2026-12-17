import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Matrix.Block

/- Simultaneous approximation of triangular changes of coordinates.
Use one embedding per conjugate pair. All coefficients stay in K and
the approximants are invertible at every index, not just eventually. -/
namespace Erdos137.Scalar
open NumberField InfinitePlace InfinitePlace.Completion Filter Topology Matrix
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem weak_seq (z : InfinitePlace K → ℂ) :
    ∃ f : ℕ → K, ∀ v : InfinitePlace K,
      Tendsto (fun n => v.embedding (f n)) atTop (𝓝 (z v)) := by
  have hx (v : InfinitePlace K) : ∃ x : v.Completion, extensionEmbedding v x = z v :=
    surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex v) _
  choose x hx using hx
  have hd : DenseRange (algebraMap K ((v : InfinitePlace K) → v.Completion)) :=
    InfiniteAdeleRing.denseRange_algebraMap K
  obtain ⟨y,hy,h⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose f hf using hy
  refine ⟨f,fun v => ?_⟩
  have ht := ((isometry_extensionEmbedding v).continuous.tendsto (x v)).comp
    (tendsto_pi_nhds.mp h v)
  rw [hx v] at ht
  simpa [Function.comp_def,← hf] using ht

theorem weak_nonzero (z : InfinitePlace K → ℂ) (hz : ∀ v, z v ≠ 0) :
    ∃ f : ℕ → K, (∀ n, f n ≠ 0) ∧ ∀ v : InfinitePlace K,
      Tendsto (fun n => v.embedding (f n)) atTop (𝓝 (z v)) := by
  classical
  obtain ⟨g,hg⟩ := weak_seq z
  refine ⟨fun n => if g n = 0 then 1 else g n,?_,?_⟩
  · intro n
    by_cases h : g n = 0 <;> simp [h]
  · intro v
    apply (hg v).congr'
    filter_upwards [(hg v).eventually_ne (hz v)] with n hn
    have he : g n ≠ 0 := fun h => hn (by simp [h])
    simp [he]

theorem weak_triangular {I : Type} [LinearOrder I] [Fintype I]
    (T : InfinitePlace K → Matrix I I ℂ)
    (hu : ∀ v i j, j < i → T v i j = 0) (hd : ∀ v i, T v i i ≠ 0) :
    ∃ M : ℕ → Matrix I I K, (∀ n i j, j < i → M n i j = 0) ∧
      (∀ n, (M n).det ≠ 0) ∧ ∀ (v : InfinitePlace K) i j,
        Tendsto (fun n => v.embedding (M n i j)) atTop (𝓝 (T v i j)) := by
  have he (i j : I) : ∃ f : ℕ → K, (j < i → ∀ n, f n = 0) ∧
      (i = j → ∀ n, f n ≠ 0) ∧ ∀ v : InfinitePlace K,
      Tendsto (fun n => v.embedding (f n)) atTop (𝓝 (T v i j)) := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact ⟨fun _ => 0,fun _ _ => rfl,fun e => (h.ne e.symm).elim,
        fun v => by simp [hu v i j h]⟩
    · obtain ⟨f,hf,ht⟩ := weak_nonzero (fun v => T v j j) (fun v => hd v j)
      exact ⟨f,by simp,fun _ => hf,ht⟩
    · obtain ⟨f,hf⟩ := weak_seq (fun v => T v i j)
      exact ⟨f,fun e => (h.not_gt e).elim,fun e => (h.ne e).elim,hf⟩
  choose f hf using he
  let M (n : ℕ) : Matrix I I K := Matrix.of (fun i j => f i j n)
  have ht (n : ℕ) (i j : I) (h : j < i) : M n i j = 0 := (hf i j).1 h n
  refine ⟨M,ht,?_,fun v i j => (hf i j).2.2 v⟩
  intro n
  rw [Matrix.det_of_isUpperTriangular (M := M n) (by exact fun _ _ h => ht n _ _ h)]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hf i i).2.1 rfl n)
end
end Erdos137.Scalar
