import ScalarRounds

/- A graph construction that uses one fixed subspace and one projection
for all slots and levels. The input levels are direct products even after
many successive exchanges. Each step has a full auxiliary copy of V. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section

variable {K V S : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- S can contain both the slot and its level. The domain P and linear
map read are independent of this combined index. -/
structure Chain (K V S : Type) [Field K] [AddCommGroup V] [Module K V] where
  U : Type
  [addU : AddCommGroup U]
  [moduleU : Module K U]
  [finiteU : FiniteDimensional K U]
  P : Submodule K U
  read : U →ₗ[K] V
  onto : ∀ v, ∃ x ∈ P, read x = v
  input : S → Submodule K U

attribute [instance] Chain.addU Chain.moduleU Chain.finiteU
namespace Chain

def output (A : Chain K V S) (s : S) : Submodule K V :=
  (A.P ⊓ A.input s).map A.read

def start (L : S → Submodule K V) : Chain K V S where
  U := V
  P := ⊤
  read := LinearMap.id
  onto v := ⟨v,Submodule.mem_top,rfl⟩
  input := L

theorem output_start (L : S → Submodule K V) : (start L).output = L := by
  funext s
  change (⊤ ⊓ L s).map LinearMap.id = _
  rw [top_inf_eq,Submodule.map_id]

def raise (A : Chain K V S) (M : S → Submodule K V) : Chain K V S where
  U := A.U × V
  P := A.P.prod ⊤
  read := A.read.coprod LinearMap.id
  onto v := ⟨(0,v),⟨A.P.zero_mem,Submodule.mem_top⟩,by simp⟩
  input s := (A.input s).prod (M s)

def lower (A : Chain K V S) (M : S → Submodule K V) : Chain K V S where
  U := A.U × V
  P := A.P.prod ⊤ ⊓ ker (A.read.coprod (-LinearMap.id))
  read := A.read.comp (fst K A.U V)
  onto v := by
    obtain ⟨x,hx,hv⟩ := A.onto v
    exact ⟨(x,v),⟨⟨hx,Submodule.mem_top⟩,by simp [hv]⟩,hv⟩
  input s := (A.input s).prod (M s)

theorem output_raise (A : Chain K V S) (M : S → Submodule K V) (s : S) :
    (A.raise M).output s = A.output s ⊔ M s := by
  change (A.P.prod ⊤ ⊓ (A.input s).prod (M s)).map (A.read.coprod LinearMap.id) = _
  have he : A.P.prod ⊤ ⊓ (A.input s).prod (M s) = (A.P ⊓ A.input s).prod (M s) := by
    ext ⟨x,y⟩
    simp [and_assoc]
  rw [he,coprod_map_prod,Submodule.map_id]
  rfl

theorem output_lower (A : Chain K V S) (M : S → Submodule K V) (s : S) :
    (A.lower M).output s = A.output s ⊓ M s := by
  change ((A.P.prod ⊤ ⊓ ker (A.read.coprod (-LinearMap.id))) ⊓
    (A.input s).prod (M s)).map (A.read.comp (fst K A.U V)) = _
  ext v
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨⟨hx,_⟩,hxy⟩,⟨hl,hy⟩⟩,rfl⟩
    have he : A.read x = y := by simpa [← sub_eq_add_neg,sub_eq_zero] using hxy
    exact ⟨⟨x,⟨hx,hl⟩,rfl⟩,show A.read x ∈ M s by rw [he]; exact hy⟩
  · rintro ⟨⟨x,⟨hx,hl⟩,rfl⟩,hy⟩
    exact ⟨(x,A.read x),⟨⟨⟨hx,Submodule.mem_top⟩,by simp⟩,⟨hl,hy⟩⟩,rfl⟩

omit [FiniteDimensional K V] in
/-- The auxiliary output in an increase is the previous-order intersection. -/
theorem displaced_raise (A : Chain K V S) (M : S → Submodule K V) (s : S) :
    (((A.P ⊓ A.input s).prod (M s)) ⊓ ker (A.read.coprod LinearMap.id)).map
      (snd K A.U V) = A.output s ⊓ M s := by
  ext v
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,he⟩,rfl⟩
    have h : A.read x + y = 0 := he
    exact ⟨⟨-x,neg_mem hx,by rw [map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]; rfl⟩,hy⟩
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨(-x,A.read x),⟨⟨neg_mem hx,hy⟩,by simp⟩,rfl⟩

omit [FiniteDimensional K V] in
theorem displaced_lower (A : Chain K V S) (M : S → Submodule K V) (s : S) :
    ((A.P ⊓ A.input s).prod (M s)).map (A.read.coprod (-LinearMap.id)) =
      A.output s ⊔ M s := by
  rw [coprod_map_prod]
  have he : (M s).map (-LinearMap.id) = M s := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact neg_mem hx
    · intro hv
      exact ⟨-v,neg_mem hv,by simp⟩
  rw [he]
  rfl

def step (A : Chain K V S) (u : Bool × (S → Submodule K V)) : Chain K V S :=
  if u.1 then A.raise u.2 else A.lower u.2

def move (L : S → Submodule K V) (u : Bool × (S → Submodule K V)) :
    S → Submodule K V := fun s => if u.1 then L s ⊔ u.2 s else L s ⊓ u.2 s

theorem run (A : Chain K V S) (xs : List (Bool × (S → Submodule K V))) :
    (xs.foldl step A).output = xs.foldl move A.output := by
  induction xs generalizing A with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext s
    simp only [step,move]
    split
    · exact output_raise _ _ _
    · exact output_lower _ _ _

theorem run_dim (A : Chain K V S) (xs : List (Bool × (S → Submodule K V))) :
    finrank K (xs.foldl step A).U = finrank K A.U + xs.length*finrank K V := by
  induction xs generalizing A with
  | nil => rw [List.foldl_nil,List.length_nil,zero_mul,add_zero]
  | cons u xs ih =>
    have he : finrank K (A.step u).U = finrank K A.U + finrank K V := by
      rcases u with ⟨b,M⟩
      cases b <;> exact Module.finrank_prod
    rw [List.foldl_cons,ih,he,List.length_cons,Nat.add_mul,one_mul]
    omega

end Chain
end
end Erdos137.Scalar
