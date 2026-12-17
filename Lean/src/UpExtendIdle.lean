import UpExtendUpdate
namespace Erdos137.Relative.Hermite
open Finset Layer
open scoped Classical BigOperators
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] (N : Node I) (e : I ↪ J)

theorem Node.squeeze_idle (p : State J) {j : J} (hj : j ∉ Set.range e)
    (hz : ∀ l, p.Z j l = 0) (l : J) : (N.extend e).squeeze p.hz j l = 0 := by
  have h₀ (x : Vec J) : run p.Z x j = 0 := by simp [run_act,act,hz]
  have h₁ (x : Vec J) : run (flip (N.extend e).C) x j = 0 := by
    rw [run_flip,Node.extend_C]
    simp [bar,inj_out e _ hj]
  have h₂ (x : Vec J) : (N.extend e).solveJ p.hz x j = x j := by
    rw [(N.extend e).solve_eq p.hz x,Pi.sub_apply,h₀,sub_zero]
  have he (M : Mat J) : run M (Pi.single l 1) j = M j l := by
    rw [run_act,act,sum_eq_single l]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    simp
  rw [← he ((N.extend e).squeeze p.hz),Node.squeeze,run_mat]
  simp only [LinearMap.comp_apply,Node.idle_T _ _ _ hj,h₂,LinearMap.add_apply,Pi.add_apply,
    h₀,h₁,add_zero]

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Node.squeeze_idle
