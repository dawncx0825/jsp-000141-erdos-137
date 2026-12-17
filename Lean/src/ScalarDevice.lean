import ScalarRoute

/- Track both halves of the flag including their actual projections. -/
namespace Erdos137.Scalar.Chain
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def carry (fs : List (U →ₗ[K] V)) := fs.map (fun f => f.comp (fst K U V))

theorem incoming {L : S → Submodule K U} {ts : List (S → Submodule K V)}
    {fs : List (U →ₗ[K] V)} (h : Route L ⊤ ⊥ fs ts) (M : S → Submodule K V) :
    Route (fun s => (L s).prod (M s)) ⊤ ⊥ (carry fs ++ [LinearMap.snd K U V]) (ts ++ [M]) := by
  have hl := h.prod M ⊤
  rw [Submodule.prod_top] at hl
  refine hl.append (.cons (snd K U V) ?_ ?_ ?_ (.nil _))
  · intro v
    exact ⟨(0,v),⟨Submodule.zero_mem _,Submodule.mem_top⟩,rfl⟩
  · ext ⟨x,y⟩
    simp
  · intro s
    ext v
    constructor
    · rintro ⟨⟨x,y⟩,⟨_,⟨_,hy⟩⟩,rfl⟩
      exact hy
    · intro hv
      exact ⟨(0,v),⟨⟨Submodule.zero_mem _,Submodule.mem_top⟩,⟨(L s).zero_mem,hv⟩⟩,rfl⟩

def Device (A : Chain K V S) (fs gs : List (A.U →ₗ[K] V))
    (xs ys : List (S → Submodule K V)) : Prop :=
  Route A.input ⊤ A.P fs xs ∧ Route A.input (A.P ⊓ ker A.read) ⊥ gs ys

theorem Device.route {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    {fs gs : List (A.U →ₗ[K] V)} (h : A.Device fs gs xs ys) :
    Route A.input ⊤ ⊥ (fs ++ A.read :: gs) (xs ++ A.output :: ys) :=
  h.1.append (.cons A.read A.onto rfl (fun _ => rfl) h.2)

variable [FiniteDimensional K V]

theorem device_start (L : S → Submodule K V) : (start L).Device [] [] [] [] := by
  refine ⟨.nil _,?_⟩
  change Route L (⊤ ⊓ ker LinearMap.id) ⊥ [] []
  rw [LinearMap.ker_id,top_inf_eq]
  exact .nil _

theorem Device.raise {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    {fs gs : List (A.U →ₗ[K] V)} (h : A.Device fs gs xs ys) (M : S → Submodule K V) :
    (A.raise M).Device (carry fs) (snd K A.U V :: carry gs) xs (residue A.output (true,M) :: ys) := by
  have hl := h.1.prod M ⊤
  have hr := h.2.prod M ⊥
  rw [Submodule.prod_top] at hl
  rw [Submodule.prod_bot] at hr
  refine ⟨hl,.cons (snd K A.U V) ?_ ?_ ?_ hr⟩
  · intro v
    obtain ⟨x,hx,hv⟩ := A.onto (-v)
    exact ⟨(x,v),⟨⟨hx,Submodule.mem_top⟩,show A.read x + v = 0 by rw [hv,neg_add_cancel]⟩,rfl⟩
  · ext ⟨x,y⟩
    change ((x ∈ A.P ∧ y ∈ (⊤ : Submodule K V)) ∧ A.read x + y = 0) ∧ y = 0 ↔
      (x ∈ A.P ∧ A.read x = 0) ∧ y ∈ (⊥ : Submodule K V)
    by_cases hy : y = 0 <;> simp [hy]
  · intro s
    change ((A.P.prod ⊤ ⊓ ker (A.read.coprod LinearMap.id)) ⊓
      (A.input s).prod (M s)).map (snd K A.U V) = _
    rw [inf_right_comm]
    have he : A.P.prod ⊤ ⊓ (A.input s).prod (M s) = (A.P ⊓ A.input s).prod (M s) := by
      ext ⟨x,y⟩
      simp [and_assoc]
    change ((A.P.prod ⊤ ⊓ (A.input s).prod (M s)) ⊓ ker _).map _ = _
    rw [he]
    exact A.displaced_raise M s

theorem Device.lower {A : Chain K V S} {xs ys : List (S → Submodule K V)}
    {fs gs : List (A.U →ₗ[K] V)} (h : A.Device fs gs xs ys) (M : S → Submodule K V) :
    (A.lower M).Device (carry fs ++ [A.read.coprod (-LinearMap.id)]) (carry gs) (xs ++ [residue A.output (false,M)]) ys := by
  have hl := h.1.prod M ⊤
  have hr := h.2.prod M ⊥
  rw [Submodule.prod_top] at hl
  rw [Submodule.prod_bot] at hr
  refine ⟨hl.append (.cons (A.read.coprod (-LinearMap.id)) ?_ rfl ?_ (.nil _)),?_⟩
  · intro v
    exact ⟨(0,-v),⟨A.P.zero_mem,Submodule.mem_top⟩,by simp⟩
  · intro s
    have he : A.P.prod ⊤ ⊓ (A.input s).prod (M s) = (A.P ⊓ A.input s).prod (M s) := by
      ext ⟨x,y⟩
      simp [and_assoc]
    rw [he]
    exact A.displaced_lower M s
  · have he : (A.lower M).P ⊓ ker (A.lower M).read = (A.P ⊓ ker A.read).prod ⊥ := by
      ext ⟨x,y⟩
      change ((x ∈ A.P ∧ y ∈ (⊤ : Submodule K V)) ∧ A.read x + -y = 0) ∧ A.read x = 0 ↔
        (x ∈ A.P ∧ A.read x = 0) ∧ y ∈ (⊥ : Submodule K V)
      by_cases hx : A.read x = 0 <;> simp [hx]
    rw [he]
    exact hr


end
end Erdos137.Scalar.Chain
