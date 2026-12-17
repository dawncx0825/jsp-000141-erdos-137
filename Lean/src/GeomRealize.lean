import GeomLattice
import GeomInteger
import Mathlib.Analysis.Matrix.Order

namespace Erdos137.Relative
open NumberField Real Finset Filter Topology Matrix
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
noncomputable section

variable {E M I : Type} [Field E] [NumberField E] [Fintype M] [Fintype I]

def targetRows (v : InfinitePlace E) (Λ : ℝ) (rows : I → M → E) : Matrix I M ℂ :=
  Matrix.of (fun i j => v.embedding (rows i j)/(Λ:ℂ))

def scaledRows (v : InfinitePlace E) (b : I → ℝ) (rows : I → M → E)
    (a : ℕ → I → ℕ) (k : ℕ) : Matrix I M ℂ :=
  Matrix.of (fun i j => (exp (-b i):ℂ) * (v.embedding ((a k i:E)*rows i j)/(k:ℂ)))

def scaledFiller (v : InfinitePlace E) (A : ℕ → M → M → 𝓞 E) (k : ℕ) : Matrix M M ℂ :=
  Matrix.of (fun i j => v.embedding (A k i j)/(k:ℂ))

def scaledGraph (v : InfinitePlace E) (b : I → ℝ) (rows : I → M → E)
    (a : ℕ → I → ℕ) (A : ℕ → M → M → 𝓞 E) (k : ℕ) : Matrix M M ℂ :=
  let R := scaledRows v b rows a k
  let S := scaledFiller v A k
  (2*((k:ℂ)⁻¹)^2) • (1 : Matrix M M ℂ) + Sᴴ*S + Rᴴ*R

omit [Fintype M] in
private theorem gram_limit {A : ℕ → Matrix I M ℂ} {B : Matrix I M ℂ}
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))) (i j : M) :
    Tendsto (fun k => ((A k)ᴴ * A k) i j) atTop (𝓝 ((Bᴴ*B) i j)) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact tendsto_finsetSum univ (fun l _ => (h l i).star.mul (h l j))

omit [NumberField E] [Fintype M] [Fintype I] in
private theorem row_limit {Λ : ℝ} (hΛ : 0 < Λ) (b : I → ℝ) (rows : I → M → E)
    (a : ℕ → I → ℕ)
    (ha : ∀ i, Tendsto (fun k => (a k i:ℝ)/k) atTop (𝓝 (exp (b i-log Λ))))
    (v : InfinitePlace E) (i : I) (j : M) :
    Tendsto (fun k => scaledRows v b rows a k i j) atTop
      (𝓝 (targetRows v Λ rows i j)) := by
  have h := (((Complex.continuous_ofReal.tendsto _).comp (ha i)).mul_const
    (v.embedding (rows i j))).const_mul (exp (-b i):ℂ)
  have eq : exp (-b i)*exp (b i-log Λ) = Λ⁻¹ := by
    rw [← exp_add,show -b i + (b i-log Λ) = -log Λ by ring,exp_neg,exp_log hΛ]
  rw [← mul_assoc,← Complex.ofReal_mul,eq,Complex.ofReal_inv,← div_eq_inv_mul] at h
  apply h.congr'
  filter_upwards with k
  simp only [scaledRows,Matrix.of_apply,Function.comp_def,Complex.ofReal_div,
    Complex.ofReal_natCast,map_mul,map_natCast]
  ring

/-- Realize all target dual forms at once by integral graph rows, with
only the original rows having nonzero order. The filler matrix completes
the residual positive semidefinite form at each infinite place. -/
theorem realize_graph [IsTotallyComplex E] {Λ : ℝ} (hΛ : 0 < Λ)
    (b : I → ℝ) (rows : I → M → E) (Q : InfinitePlace E → Matrix M M ℂ)
    (hQ : ∀ v, (Q v - (targetRows v Λ rows)ᴴ * targetRows v Λ rows).PosSemidef) :
    ∃ (a : ℕ → I → ℕ) (A : ℕ → M → M → 𝓞 E),
      (∀ k i j, IsIntegral ℤ ((a k i:E)*rows i j)) ∧
      (∀ᶠ k in atTop, ∀ i, 0 < a k i) ∧
      (∀ i, Tendsto (fun k => log (a k i:ℝ)-log (k:ℝ)) atTop (𝓝 (b i-log Λ))) ∧
      ∀ v i j, Tendsto (fun k => scaledGraph v b rows a A k i j) atTop (𝓝 (Q v i j)) := by
  obtain ⟨a,hi,hp,hr,hl⟩ := integer_rows rows (fun i => b i-log Λ)
  have hS (v : InfinitePlace E) : ∃ S : Matrix M M ℂ,
      Q v - (targetRows v Λ rows)ᴴ * targetRows v Λ rows = Sᴴ*S :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hQ v).nonneg
  choose S hS using hS
  choose A hA using fun i j => round_infinite (E:=E) (fun v => S v i j)
  refine ⟨a,fun k i j => A i j k,hi,hp,hl,?_⟩
  intro v i j
  have hg : Tendsto (fun k : ℕ => 2*((k:ℂ)⁻¹)^2 * (1 : Matrix M M ℂ) i j) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).pow 2).const_mul (2:ℂ)).mul_const
      ((1 : Matrix M M ℂ) i j)
  have hA' : ∀ x y, Tendsto (fun k => scaledFiller v (fun k i j => A i j k) k x y) atTop
      (𝓝 (S v x y)) := fun x y => hA x y v
  have h := (hg.add (gram_limit (A:=fun k => scaledFiller v (fun k i j => A i j k) k)
    hA' i j)).add (gram_limit (A:=scaledRows v b rows a) (row_limit hΛ b rows a hr v) i j)
  rw [zero_add,← hS v,Matrix.sub_apply,sub_add_cancel] at h
  exact h

end
end Erdos137.Relative
#print axioms Erdos137.Relative.realize_graph
