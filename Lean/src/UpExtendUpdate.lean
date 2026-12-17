import UpExtendSolve
namespace Erdos137.Relative.Hermite
open Finset Layer
open scoped Classical BigOperators
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] (N : Node I) (e : I ↪ J)

namespace Node
variable (p : State J) (h : Vec I)

def localInput := p.W ∘ e + h + run (restrictMat e p.Z) (bar h)
def localSolution := N.solveJ (strict_restrict e p.hz) (localInput e p h)

theorem shifted_view : shifted p (injectVec e h) ∘ e = localInput e p h := by
  unfold shifted localInput
  rw [inj_bar,← run_restrict]
  funext i
  simp

theorem extend_view :
    (N.extend e).solveJ p.hz (shifted p (injectVec e h)) ∘ e = N.localSolution e p h := by
  rw [extend_solve,shifted_view]
  rfl

theorem extend_active (i : I) :
    ((N.extend e).update p (injectVec e h)).W (e i) = run N.T (N.localSolution e p h) i := by
  simp only [update,transformed,extend_T,extend_view]

theorem extend_inactive {j : J} (hj : j ∉ Set.range e) :
    ((N.extend e).update p (injectVec e h)).W j = p.W j +
      ∑ k, p.Z j (e k) * (bar h - run N.C (N.localSolution e p h)) k := by
  let y := (N.extend e).solveJ p.hz (shifted p (injectVec e h))
  have he : y = p.W + injectVec e h + run p.Z (bar (injectVec e h) -
      run (N.extend e).C y) := (N.extend e).transfer p.hz p.W _
  rw [extend_C,show y ∘ e = N.localSolution e p h from extend_view N e p h,
      inj_bar,inject_sub] at he
  change run (N.extend e).T y j = _
  rw [idle_T _ _ _ hj,he,Pi.add_apply,Pi.add_apply,inj_out e h hj,add_zero,run_inject]

theorem extend_amplitude :
    (N.extend e).amplitude p (injectVec e h) =
      pairing (bar h) (p.W ∘ e + p.W ∘ e + h + run (restrictMat e p.Z) (bar h)) -
      pairing (localInput e p h) (run N.C (N.localSolution e p h)) := by
  rw [amplitude,extend_C,extend_view,inject_pairing,shifted_view,inj_bar,pairing_inject,
    ← run_restrict]
  congr 2
  funext i
  simp

end Node
end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.extend_active
#print axioms Erdos137.Relative.Hermite.Node.extend_inactive
#print axioms Erdos137.Relative.Hermite.Node.extend_amplitude
