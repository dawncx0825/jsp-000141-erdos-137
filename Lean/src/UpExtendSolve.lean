import UpExtend
namespace Erdos137.Relative.Hermite
open Finset Layer
open scoped Classical BigOperators
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] (N : Node I) (e : I ↪ J)

theorem inj_bar (x : Vec I) : bar (injectVec e x) = injectVec e (bar x) := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    simp [bar]
  simp [bar,inj_out e x h,inj_out e _ h]

theorem pairing_inject (h : Vec I) (x : Vec J) :
    pairing (injectVec e h) x = pairing h (x ∘ e) := by
  rw [pairing,sum_inject e]
  · simp [pairing]
  exact fun j hj => by simp [inj_out e _ hj]

theorem inject_pairing (x : Vec J) (h : Vec I) :
    pairing x (injectVec e h) = pairing (x ∘ e) h := by
  rw [pairing,sum_inject e]
  · simp [pairing]
  exact fun j hj => by simp [inj_out e _ hj]

theorem inject_sub (x y : Vec I) : injectVec e x - injectVec e y = injectVec e (x-y) := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h; simp
  simp [inj_out e _ h]

namespace Node

theorem extend_C (x : Vec J) :
    run (N.extend e).C x = injectVec e (run N.C (x ∘ e)) := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [injectVec_at]
    exact congrFun (block_view (unitEmb e) (fun _ => N.C) 0 x ()) i
  rw [inj_out e _ h]
  exact (block_apply_idle (unitEmb e) (fun _ => N.C) 0 x (inj_idle e h)).trans (zero_mul _)

theorem extend_T (x : Vec J) (i : I) :
    run (N.extend e).T x (e i) = run N.T (x ∘ e) i :=
  congrFun (block_view (unitEmb e) (fun _ => N.T) 1 x ()) i

theorem idle_T (x : Vec J) {j : J} (hj : j ∉ Set.range e) :
    run (N.extend e).T x j = x j :=
  (block_apply_idle (unitEmb e) (fun _ => N.T) 1 x (inj_idle e hj)).trans (one_mul _)

theorem extend_solve {Z : Mat J} (hz : Strict Z) (x : Vec J) :
    (N.extend e).solveJ hz x ∘ e = N.solveJ (strict_restrict e hz) (x ∘ e) := by
  let y := (N.extend e).solveJ hz x
  have he : y = x - run Z (injectVec e (run N.C (y ∘ e))) := by
    rw [← extend_C]
    exact (N.extend e).solve_eq hz x
  apply N.injective_J _ (strict_restrict e hz)
  rw [show N.J (restrictMat e Z) (N.solveJ (strict_restrict e hz) (x ∘ e)) = x ∘ e
    from apply_inv _ _ _]
  change y ∘ e + run (restrictMat e Z) (run N.C (y ∘ e)) = x ∘ e
  rw [← run_restrict]
  exact funext fun i => congrFun (eq_sub_iff_add_eq.mp he) (e i)

end Node
end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.extend_solve

