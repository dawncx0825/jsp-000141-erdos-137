import GeomLayer
import GeomNodeIteration
namespace Erdos137.Relative.Hermite
open Finset Layer
open scoped Classical BigOperators
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] (N : Node I) (e : I ↪ J)

def unitEmb : Unit × I ↪ J := ⟨fun p => e p.2,fun p q h =>
  Prod.ext (Subsingleton.elim ..) (e.injective h)⟩

def injectVec (h : Vec I) := scatter (unitEmb e) (fun _ => h)
def restrictMat (Z : Mat J) : Mat I := fun i k => Z (e i) (e k)
def Node.extend := node (unitEmb e) (fun _ => N)

@[simp] theorem injectVec_at (h : Vec I) (i : I) : injectVec e h (e i) = h i :=
  scatter_at (unitEmb e) (fun _ => h) () i

theorem inj_idle {j : J} (h : j ∉ Set.range e) : j ∈ idle (unitEmb e) := by
  refine mem_compl.mpr ?_
  rintro hx
  obtain ⟨⟨_,i⟩,_,hi⟩ := mem_image.mp hx
  exact h ⟨i,hi⟩

theorem inj_out (h : Vec I) {j : J} (hj : j ∉ Set.range e) : injectVec e h j = 0 :=
  scatter_idle _ _ (inj_idle e hj)

theorem sum_inject {R : Type} [AddCommMonoid R] (f : J → R)
    (h : ∀ j, j ∉ Set.range e → f j = 0) : (∑ j, f j) = ∑ i, f (e i) := by
  rw [← sum_subset (subset_univ (univ.image e)) (fun j _ hj =>
    h j (by rintro ⟨i,rfl⟩; exact hj (mem_image_of_mem e (mem_univ _)))),
    sum_image e.injective.injOn]

theorem run_inject (Z : Mat J) (h : Vec I) (j : J) :
    run Z (injectVec e h) j = ∑ i, Z j (e i) * h i := by
  rw [run_act,act,sum_inject e]
  · simp
  intro k hk; simp [inj_out e h hk]

theorem run_restrict (Z : Mat J) (h : Vec I) :
    run Z (injectVec e h) ∘ e = run (restrictMat e Z) h := funext fun i => run_inject e Z h (e i)

theorem strict_restrict {Z : Mat J} (hz : Strict Z) : Strict (restrictMat e Z) := by
  intro x hx
  have hnx : injectVec e x ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa using congrFun h (e i)
  have hu := hz _ hnx
  have hi : (∑ j, ‖injectVec e x j‖^2) = ∑ i, ‖x i‖^2 := by
    rw [sum_inject e]
    · simp
    exact fun j hj => by simp [inj_out e x hj]
  rw [hi,← run_act] at hu
  rw [← run_act,← run_restrict]
  refine lt_of_le_of_lt ?_ hu
  simp only [Function.comp_apply]
  rw [← sum_image e.injective.injOn (f:=fun j => ‖run Z (injectVec e x) j‖ ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem Node.extend_cost (h : Vec I) :
    (N.extend e).localCost (injectVec e h) = N.localCost h := by
  simpa only [Node.extend,injectVec,Fintype.sum_unique] using
    local_sum (unitEmb e) (fun _ => N) (fun _ => h)

end
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.strict_restrict
#print axioms Erdos137.Relative.Hermite.Node.extend_cost
