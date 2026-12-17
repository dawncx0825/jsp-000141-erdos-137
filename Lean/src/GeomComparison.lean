import GeomPrefix

namespace Erdos137.Relative
open Erdos137.Scalar NumberField Real Matrix Finset Filter Topology
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

variable {I J E M : Type} [Fintype I] [Fintype J] [Field E] [NumberField E]
  [Fintype M]

/-- The graph includes the two auxiliary families of order zero, namely
the coordinate rows (hence 2I) and the residual integral matrix. -/
def rawGraph (v : InfinitePlace E) (b : I → ℝ) (rows : I → M → E)
    (a : I → ℕ) (A : M → M → 𝓞 E) : Matrix M M ℂ :=
  let S := Matrix.of (fun i j => v.embedding (A i j))
  let R := Matrix.of (fun i j => (exp (-b i):ℂ) * v.embedding ((a i:E)*rows i j))
  (2:ℂ) • (1 : Matrix M M ℂ) + Sᴴ*S + Rᴴ*R

omit [Fintype M] in
private theorem scale_gram (k : ℕ) (hk : 0 < k) (R : Matrix I M ℂ) :
    ((k:ℂ)^2) • (((k:ℂ)⁻¹ • R)ᴴ * ((k:ℂ)⁻¹ • R)) = Rᴴ * R := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [conjTranspose_smul,star_inv₀,star_natCast,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul,show (k:ℂ)^2*(k:ℂ)⁻¹*(k:ℂ)⁻¹ = 1 by field_simp,one_smul]

omit [NumberField E] in
theorem raw_scaled (v : InfinitePlace E) (b : I → ℝ) (rows : I → M → E)
    (a : ℕ → I → ℕ) (A : ℕ → M → M → 𝓞 E) (k : ℕ) (hk : 0 < k) :
    ((k:ℂ)^2) • scaledGraph v b rows a A k = rawGraph v b rows (a k) (A k) := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs : scaledFiller v A k = (k:ℂ)⁻¹ • Matrix.of (fun i j => v.embedding (A k i j)) := by
    ext i j
    simp [scaledFiller,div_eq_inv_mul]
  have hr : scaledRows v b rows a k = (k:ℂ)⁻¹ • Matrix.of
      (fun i j => (exp (-b i):ℂ) * v.embedding ((a k i:E)*rows i j)) := by
    ext i j
    simp only [scaledRows,of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  unfold scaledGraph rawGraph
  dsimp only
  rw [hs,hr,smul_add,smul_add,scale_gram k hk,scale_gram k hk,smul_smul,
    show (k:ℂ)^2*(2*((k:ℂ)⁻¹)^2) = 2 by field_simp]

/-- It suffices to supply the tests for integral graph presentations.
The scaling, approximation and limits needed for the common weight
1/Λ are internal to this implication. -/
theorem comparisonOfTests [DecidableEq M] [IsTotallyComplex E] (m : ℕ) (e Λ D C V : ℝ) (T : Profile)
    (p : I → Profile) (f : J → Profile) (leaf : I → ℝ) (rows : I → M → E)
    (Q : InfinitePlace E → Matrix M M ℂ) (g : GraphMetric E M J)
    (hΛ : 0 < Λ) (hQ : ∀ v, (Q v).det ≠ 0)
    (hframe : ∀ v, (Q v - (targetRows v Λ rows)ᴴ * targetRows v Λ rows).PosSemidef)
    (hg : g.Fits Q m e C)
    (hr : (∑ i, (p i).R) = e*(m+1)*m*T.R + ∑ j, (f j).R)
    (ht : ∀ (a : I → ℕ) (A : M → M → 𝓞 E), (∀ i, 0 < a i) →
      (∀ i j, IsIntegral ℤ ((a i:E)*rows i j)) →
      let Q' := fun v => rawGraph v (fun i => (p i).B/e) rows a A
      let s := g.scale Q' a 1
      GraphTests (V + ∑ j, (f j).C) s.flags (graphDet D p s)
        (graphBlocks m e T f s) (∑ i, leaf i) (∑ i, (p i).C) (∑ i, (p i).R)) :
    V + (∑ j, (f j).C) ≤
      m*T.R*(e*(m+1)*m*T.B - e*gram m) +
      (∑ j, (f j).B*(f j).R/e) + e*(index m*C) +
        (∑ i, (p i).bill e (leaf i)) + (D + log Λ*∑ i, (p i).R) := by
  let b := fun i => (p i).B/e
  obtain ⟨a,A,hi,hp,hl,hm⟩ := realize_graph hΛ b rows Q hframe
  let B := fun k v => scaledGraph v b rows a A k
  have h := g.scale_limit (A:=B) (a:=a) (Λ:=Λ) hQ hg p hm hl
  apply common_frame m e Λ D C V T p f leaf _ hr h
  filter_upwards [hp,eventually_gt_atTop 0] with k hk hk'
  have he : (fun v => ((k:ℂ)^2) • B k v) = (fun v => rawGraph v b rows (a k) (A k)) :=
    funext fun v => raw_scaled v b rows a A k hk'
  rw [he]
  exact ht (a k) (A k) hk (hi k)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.comparisonOfTests
