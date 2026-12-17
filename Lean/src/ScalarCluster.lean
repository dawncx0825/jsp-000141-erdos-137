import ScalarMeasured
import ScalarUnion

/- Each cluster has its own set of automorphisms and its own scalar
construction. At positive levels, a slot belongs to just one cluster. -/
namespace Erdos137.Scalar.Component
open Module Submodule Setting
open scoped Classical
noncomputable section
variable {K V M : Type} [Field K] [AddCommGroup V] [Module K V] {T : M → Type}
  (A : ∀ m, Chain K V (T m × ℕ))

def pad (m : M) : Chain K V ((Σ i, T i) × ℕ) where
  U := (A m).U
  P := (A m).P
  read := (A m).read
  onto := (A m).onto
  input x := if h : x.1.1 = m then (A m).input (h ▸ x.1.2,x.2)
    else if x.2 = 0 then ⊤ else ⊥

theorem pad_here (m : M) (s : T m) (l : ℕ) :
    (pad A m).output (⟨m,s⟩,l) = (A m).output (s,l) := by
  simp [Chain.output,pad]
  rfl

theorem pad_off (m j : M) (h : j ≠ m) (s : T j) (l : ℕ) :
    (pad A m).output (⟨j,s⟩,l) = if l=0 then ⊤ else ⊥ := by
  by_cases hl : l = 0
  · simp [Chain.output,pad,h,hl]
    change ((A m).P ⊓ ⊤).map (A m).read = ⊤
    rw [inf_top_eq]
    apply top_unique
    intro v _
    exact (A m).onto v
  · simp [Chain.output,pad,h,hl]
    change ((A m).P ⊓ ⊥).map (A m).read = ⊥
    rw [inf_bot_eq,Submodule.map_bot]

variable [Fintype M] [Nonempty M]

theorem join_at (m : M) (s : T m) (l : ℕ) (hz : (A m).output (s,0) = ⊤) :
    (combined (pad A)).output (⟨m,s⟩,l) = (A m).output (s,l) := by
  by_cases hl : l=0
  · rw [hl,hz]
    apply top
    intro j
    by_cases hj : m = j
    · subst j
      rw [pad_here,hz]
    · rw [pad_off A _ _ hj,ite_eq_left rfl]
  · have h : ∀ i, i ≠ m → (pad A i).output (⟨m,s⟩,l) = ⊥ := by
      intro i hi
      rw [pad_off A _ _ (Ne.symm hi),ite_eq_right hl]
    exact (single (pad A) _ m h).1.trans (pad_here A m s l)

theorem join_zero (m : M) (s : T m) (l : ℕ) (hl : 0 < l) :
    Submodule.pi Set.univ (fun i => (pad A i).output (⟨m,s⟩,l)) ⊓
      LinearMap.ker (total (K := K) (V := V) (M := M)) = ⊥ := by
  refine (single (pad A) _ m ?_).2
  intro i hi
  rw [pad_off A _ _ (Ne.symm hi),ite_eq_right hl.ne']
end
end Erdos137.Scalar.Component
