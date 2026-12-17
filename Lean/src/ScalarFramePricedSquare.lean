import ScalarFrameCovers
import ScalarFrameSort

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Erdos137.Up Erdos137.Relative
open scoped Classical BigOperators
noncomputable section
variable {K J N : Type} [Field K] [NumberField K] [DecidableEq J] [Fintype J]
  [Fintype N] [DecidableEq N] {n : ℕ}

def baseSizes (K N : Type) [Field K] (b : J → ℝ) (_ : K →+* ℂ)
    (j : GraphIndex J N ⊕ N) : ℝ :=
  Real.exp (Sum.elim (Sum.elim b (fun _ => 0)) (fun _ => 0) j)

theorem width_diag (b : J → ℝ) (σ : K →+* ℂ) :
    (fromBlocks (widths N b) 0 0 (1 : Matrix N N ℂ)) =
      diagonal (fun j => (baseSizes K N b σ j:ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [widths,diagonal_apply,Matrix.one_apply,baseSizes]

variable (v : InfinitePlace K) (b : J → ℝ)
    (R : J → Coordinates n J → K) (z : J → ℕ)
    (A : Coordinates n J → Coordinates n J → 𝓞 K)
    (hi : ∀ i j, IsIntegral ℤ ((z i:K)*R i j)) (o : Option J → ℕ)

local notation "C" => Coordinates n J
local notation "G" => GraphIndex J (Coordinates n J)

theorem priced_square :
    let e := arrange (pureKey G n o)
    Cold.squareRows (byRow (graphRows R z A hi) o) e v.embedding (baseSizes K C b v.embedding) =
      (pricedTest (widths C b) (weightedRows v b R z A hi) (1 : Matrix C C ℂ)).submatrix e e := by
  intro e
  rw [priced_full,width_diag b v.embedding]
  ext i j
  simp only [Cold.squareRows,mul_diagonal,submatrix_apply,id_eq]
  rfl

theorem prefix_priced {l d : ℕ} (U : Matrix (Fin d) C ℂ)
    (hu : Covers U (fun j => o (part j) < l)) :
    prefixLog (graphRows R z A hi) o (baseSizes K C b) v.embedding (blockDepth G n o l) =
      logNorm (pricedTest (widths C b) (weightedRows v b R z A hi) U) := by
  obtain ⟨f,hf,hfs,he⟩ := hu
  unfold prefixLog
  rw [priced_square]
  refine sorted_prefix _ _ _ _ (Sum.map id f) (Sum.map_injective.mpr ⟨Function.injective_id,hf⟩)
    ?_ ?_
  · rintro (i|j)
    · exact iff_of_true (Nat.zero_lt_succ _) ⟨.inl i,rfl⟩
    change o (part j) + 1 < l+1 ↔ _
    dsimp only at hfs
    rw [Nat.add_lt_add_iff_right,hfs]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨.inr i,rfl⟩
    rintro ⟨i|i,h⟩
    · cases h
    exact ⟨i,Sum.inr.inj h⟩
  rw [priced_blocks,priced_blocks]
  rintro (i|i) (j|j) <;> simp [he,Matrix.one_apply,eq_comm]

end
end Erdos137.Scalar.Frame.Polar
