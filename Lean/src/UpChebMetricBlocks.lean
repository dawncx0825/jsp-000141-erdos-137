import UpChebMetricOrder
import UpChebMetricFlags

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k n : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : (Whole m k) → ℝ) (R : (Whole m k) → (Coordinates n (Whole m k)) → E) (z : (Whole m k) → ℕ)
  (A : (Coordinates n (Whole m k)) → (Coordinates n (Whole m k)) → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)

def panelMatrix (σ : E →+* ℂ) :=
  matrixAt (Matrix.of (hotRows f (graphRows R z A hi))) σ (baseSizes E (Coordinates n (Whole m k)) b σ)

theorem panel_matrix (w : InfinitePlace E) :
    panelMatrix f b R z A hi w.embedding =
      pricedTest (widths (Coordinates n (Whole m k)) b) (weightedRows w b R z A hi)
        (fromBlocks (rho n (complexFlag E f w.embedding)) 0 0 1) := by
  rw [panelMatrix,matrixAt,hot_eq,priced_blocks,← complex_power]
  ext (i|i|i) (j|j|j) <;>
    simp [mul_diagonal,baseSizes,widths,RingHom.mapMatrix_apply,
      Matrix.diagonal_apply,Matrix.one_apply,graphField] <;> first | rfl | split <;> simp_all

variable {d : ℕ} (hd : d ≤ n+1)

theorem cut_matrix {J γ : Type} [Fintype J] [DecidableEq J] [Fintype γ] [DecidableEq γ]
    (o : Option J → ℕ) (hd : d ≤ n+1) (ho : Function.Injective o)
    (D : Matrix γ γ ℂ) (L : Matrix γ (Coordinates n J) ℂ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    firstLog (fromBlocks D L 0 (fromBlocks M 0 0 1))
      (hotKey o γ n) (start n (o none) + d) =
    logNorm (fromBlocks D L 0 (Up.stack (Up.pick (prevMap o none) (Fin (n+1)))
      (embedMain J (Frame.restrict hd M)))) := by
  obtain ⟨u,hu,hs,he⟩ := covers_cut (γ:=γ) o hd ho
  rw [firstLog]
  refine sorted_prefix (R:=γ ⊕ Fin (Fintype.card (prev o none)+d))
    (T:=γ ⊕ Coordinates n J) _ _ _ _ (Sum.map id u)
    (Sum.map_injective.mpr ⟨Function.injective_id,hu⟩) ?_ ?_
  · rintro (i|i)
    · exact iff_of_true (by simp [hotKey,start]) ⟨.inl i,rfl⟩
    refine (hs i).trans ?_
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨.inr j,rfl⟩
    rintro ⟨j|j,hj⟩
    · cases hj
    exact ⟨j,Sum.inr.inj hj⟩
  rw [← cut_rotate]
  rintro (i|i) (j|j)
  · rfl
  · rfl
  · rfl
  simp [Matrix.mul_apply,he]

theorem at_cut (ho : Function.Injective o) (w : InfinitePlace E) :
    firstLog (panelMatrix f b R z A hi w.embedding) (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) (start n (o none) + d) =
      quotientLog b R z A hi o w (Frame.mark (Whole m k) hd (complexFlag E f w.embedding)) := by
  rw [panel_matrix,quotientLog,priced_blocks,priced_blocks,Frame.mark]
  exact cut_matrix o hd ho _ _ _

theorem row_length (ho : Function.Injective o) (w : InfinitePlace E) (ν : ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k))) → ℝ)
    (h : Tracks (panelMatrix f b R z A hi w.embedding) (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) ν) (i : Fin (n+1)) :
    ν (.inr (.inl i)) = lengthAt b R z A hi o w (complexFlag E f w.embedding) i := by
  let d := start n (o none) + (n-i.val)
  have e := tracked_sum h d (d+1) (Nat.le_succ _)
  have eq (x : ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k)))) : (d ≤ (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) x ∧ (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) x < d+1) ↔ x = .inr (.inl i) := by
    rw [← hot_row o ho x i]; unfold d; omega
  simp only [eq,sum_ite_eq',mem_univ,ite_true] at e
  rw [e,lengthAt,← at_cut f b R z A hi o (depth_le i true) ho w,
    ← at_cut f b R z A hi o (depth_le i false) ho w]
  simp [Frame.depth,d,Nat.add_assoc]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.row_length