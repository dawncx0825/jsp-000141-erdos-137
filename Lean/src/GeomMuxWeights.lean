import GeomMuxRoute

/- OAI's absolute score differences are exactly the inner edge
   scores of S §A3. Its initial score has an additional common
   head term of order T, retained here without asymptotic notation. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Real
open scoped Classical BigOperators
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

theorem drop (b : Band) (j : ℕ) :
    (bandAt b (j+1)).lo / (1-ratio b) - (bandAt b j).lo / (1-ratio b) =
      (bandAt b (j+1)).lo := by
  rw [bandAt_lo,bandAt_lo,pow_succ]
  have hr := ratio_pos b
  have hs := sub_pos.mpr (ratio_lt b)
  field_simp

theorem first (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (a : Option (P.Piece i)) :
    edgeScore P h T β i (0,a) =
      (Mux.height h T + h*T / (1-ratio (P.base i))) * (P.base i).lo + β i 0 := by
  simp [edgeScore,increment,baseScore,Mux.floorScore,Mux.coeffScore]
  ring

theorem later (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (a : Option (P.Piece i)) (j : Fin N) :
    edgeScore P h T β i (j.succ,a) =
      h*T * (bandAt (P.base i) j.succ.val).lo + β i j.succ - β i j.castSucc := by
  simp only [edgeScore,increment,Fin.cases_succ,baseScore,Mux.coeffScore,
    Fin.val_succ,Fin.val_castSucc]
  linear_combination (h*T) * drop (P.base i) j.val

theorem priced (h T : ℝ) (hh : 0 < h) (ht : 0 < T) (i : D) (t : P.Term i) :
    0 < edgeScore P h T 0 i t := by
  obtain ⟨j,a⟩ := t
  cases j using Fin.cases with
  | zero =>
    rw [first]
    have hx := sub_pos.mpr (ratio_lt (P.base i))
    have hl := (P.base i).pos
    simp only [Mux.height,Pi.zero_apply,add_zero]
    positivity
  | succ j =>
    rw [later]
    simp only [Pi.zero_apply,add_zero,sub_zero]
    exact mul_pos (mul_pos hh ht) (Band.pos _)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.first
#print axioms Erdos137.Relative.Multiplex.later
#print axioms Erdos137.Relative.Multiplex.priced
