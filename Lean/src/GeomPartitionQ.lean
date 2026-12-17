import GeomNodeAction

/- The contraction and its Hermite cost split over disjoint packets
   of potentially different ranks. Singletons may have zero covariance. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open Finset
open scoped BigOperators Classical

variable {I J : Type} {K : J → Type} [Fintype I] [Fintype J] [∀ j, Fintype (K j)]
  (e : (Σ j, K j) ≃ I) (Z : I → I → ℂ)

def restrict (x : I → ℂ) (j : J) (i : K j) := x (e ⟨j,i⟩)
def sectionZ (j : J) (i k : K j) := Z (e ⟨j,i⟩) (e ⟨j,k⟩)

structure Separated : Prop where
  off : ∀ j k, j ≠ k → ∀ (i : K j) (a : K k), Z (e ⟨j,i⟩) (e ⟨k,a⟩) = 0
  local_strict : ∀ j, Strict (sectionZ e Z j)

namespace Separated
variable {e Z} (h : Separated e Z)
include h

theorem apply (x : I → ℂ) (j : J) (i : K j) :
    act Z x (e ⟨j,i⟩) = act (sectionZ e Z j) (restrict e x j) i := by
  rw [act,← e.sum_comp (fun a => Z (e ⟨j,i⟩) a * x a),Fintype.sum_sigma,sum_eq_single j]
  · rfl
  · intro k _ hk
    exact sum_eq_zero fun a _ => by rw [h.off j k hk.symm,zero_mul]
  · simp

theorem strict : Strict Z := by
  intro x hx
  rw [← e.sum_comp (fun a => ‖act Z x a‖^2),← e.sum_comp (fun a => ‖x a‖^2),
    Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [h.apply]
  change (∑ j, ∑ i, ‖act (sectionZ e Z j) (restrict e x j) i‖^2) <
    ∑ j, ∑ i, ‖restrict e x j i‖^2
  apply sum_lt_sum
  · intro j _
    by_cases he : restrict e x j = 0
    · simp [he,act]
    exact (h.local_strict j _ he).le
  · obtain ⟨j,hj⟩ : ∃ j, restrict e x j ≠ 0 := by
      by_contra! h'
      apply hx
      funext i
      obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective i
      exact congrFun (h' j) k
    exact ⟨j,mem_univ j,h.local_strict _ _ hj⟩

theorem solve (x : I → ℂ) (j : J) :
    restrict e (solution Z h.strict x) j =
      solution (sectionZ e Z j) (h.local_strict j) (restrict e x j) := by
  refine ((h.local_strict j).solve (restrict e x j)).unique ?_ (solution_spec _ _ _)
  intro i
  have hs := solution_spec Z h.strict x (e ⟨j,i⟩)
  rw [h.apply] at hs
  exact hs

theorem split (x : I → ℂ) :
    Q Z h.strict x = ∑ j, Q (sectionZ e Z j) (h.local_strict j) (restrict e x j) := by
  simp only [Q,cost,← h.solve]
  unfold dot
  rw [← e.sum_comp,Fintype.sum_sigma]
  rfl

end Separated

theorem zero_Q (x : I → ℂ) : Q (fun _ _ : I => 0) strict_zero x = ∑ i, ‖x i‖^2 := by
  have he : x = solution (fun _ _ : I => 0) strict_zero x := by
    funext i
    simpa only [act,zero_mul,sum_const_zero,add_zero] using
      solution_spec (fun _ _ : I => 0) strict_zero x i
  rw [Q,← he,cost,dot_symm,dot_bar]

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Separated.split
#print axioms Erdos137.Relative.Hermite.zero_Q
