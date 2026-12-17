import ScalarFramePriorAssembly
namespace Erdos137.Scalar.Frame.Cold.Prior
open Shadow
open scoped Classical
noncomputable section
variable {Q X Y B : Type}

/-- Each coordinate of f depends only on its own factor in a product
presentation. Unused variables can go into any of the factors. -/
def Separated (f : Q → X → Y) : Prop :=
  ∃ D : Q → Type, (∀ q, Finite (D q)) ∧ (∀ q, Nonempty (D q)) ∧
    ∃ e : X ≃ ∀ q, D q, ∃ z : ∀ q, D q → Y, ∀ q x, f q x = z q (e x q)

def focus (q : Q) (X : Type) : X ≃ ∀ i : Q, i = q → X where
  toFun x _ _ := x
  invFun v := v q rfl
  left_inv _ := rfl
  right_inv v := by funext i h; subst i; rfl

def place_at (q : Q) (D : Q → Type) (B : Type) :
    (∀ i, D i) × B ≃ ∀ i, D i × (i = q → B) where
  toFun x i := (x.1 i,fun _ => x.2)
  invFun v := (fun i => (v i).1,(v q).2 rfl)
  left_inv _ := rfl
  right_inv v := by
    funext i
    refine Prod.ext rfl ?_
    funext h
    subst i
    rfl

theorem Separated.const [Finite X] [Nonempty X] [Nonempty Q] (c : Q → Y) :
    Separated (fun q (_ : X) => c q) := by
  let j := Classical.arbitrary Q
  exact ⟨fun q => q = j → X,fun _ => inferInstance,fun _ => inferInstance,
    focus j X,fun q _ => c q,fun _ _ => rfl⟩

theorem Separated.insert {f : Q → X → Y} (hf : Separated f)
    {Z : Type} [Finite B] [Nonempty B] (q : Q) (e : Z ≃ X × B)
    (g : B → Y) (h : Q → Z → Y)
    (hit : ∀ z, h q z = g (e z).2)
    (keep : ∀ i, i ≠ q → ∀ z, h i z = f i (e z).1) : Separated h := by
  obtain ⟨D,hD,hN,u,w,hw⟩ := hf
  let : ∀ i, Finite (D i) := hD
  let : ∀ i, Nonempty (D i) := hN
  refine ⟨fun i => D i × (i=q → B),fun _ => inferInstance,fun _ => inferInstance,
    e.trans ((Equiv.prodCongr u (Equiv.refl B)).trans (place_at q D B)),
    fun i t => if h : i = q then g (t.2 h) else w i t.1,?_⟩
  intro i z
  by_cases he : i = q
  · subst i
    simp only [dite_true,eq_self]
    exact hit z
  simp only [he,dite_false,keep i he,hw]
  rfl
end
end Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior
#print axioms Separated.const
#print axioms Separated.insert
