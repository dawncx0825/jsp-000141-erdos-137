import UpTapRegular
import ScalarFrameOrder
namespace Erdos137.Taps
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open NumberField Finset Submodule
open scoped Classical
noncomputable section
variable {E I N : Type} [Field E] [NumberField E] [DecidableEq I] [DecidableEq N]
  (M : I → N → 𝓞 E) (p : I → Prop) (e : N → Prop)

def basisSet : Set (I ⊕ N → 𝓞 E) :=
  Set.range (fun i : Subtype p => Pi.single (.inl i.val) 1) ∪
  Set.range (fun i => pureMatrix M (.inl i)) ∪
  Set.range (fun i : Subtype e => pureMatrix M (.inr i.val))

theorem basis_finite [Fintype I] [Fintype N] : (basisSet M p e).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

def letters : Submodule E (I ⊕ N → E) :=
  span E (liftRows (algebraMap (𝓞 E) E) '' basisSet M p e)

def outlet (E I N : Type) [Field E] : (N → E) →ₗ[E] (I ⊕ N → E) where
  toFun := ycoord
  map_add' _ _ := by funext j; cases j <;> simp [ycoord]
  map_smul' _ _ := by funext j; cases j <;> simp [ycoord]


theorem enters (i : I) (hi : p i) :
    outlet E I N (fun b => (M i b:E)) ∈ letters M p e := by
  let f := liftRows (algebraMap (𝓞 E) E) (I:=I ⊕ N)
  have hx : f (Pi.single (.inl i) 1) ∈ letters M p e :=
    subset_span ⟨_,Or.inl (Or.inl ⟨⟨i,hi⟩,rfl⟩),rfl⟩
  have hd : f (pureMatrix M (.inl i)) ∈ letters M p e :=
    subset_span ⟨_,Or.inl (Or.inr ⟨i,rfl⟩),rfl⟩
  convert (letters M p e).sub_mem hx hd using 1
  funext j
  cases j with
  | inl j =>
    change 0 = algebraMap (𝓞 E) E ((Pi.single (.inl i) 1 : I ⊕ N → 𝓞 E) (.inl j)) -
      algebraMap (𝓞 E) E ((1 : Matrix I I (𝓞 E)) i j)
    by_cases h : i = j <;> simp [Pi.single_apply,Matrix.one_apply,h,eq_comm]
  | inr b =>
    change (M i b:E) = algebraMap (𝓞 E) E ((Pi.single (.inl i) 1 : I ⊕ N → 𝓞 E) (.inr b)) -
      algebraMap (𝓞 E) E (-M i b)
    simp [RingOfIntegers.coe_eq_algebraMap]

theorem precedes (i : N) (hi : e i) :
    outlet E I N (Pi.single i 1) ∈ letters M p e := by
  refine subset_span ⟨pureMatrix M (.inr i),Or.inr ⟨⟨i,hi⟩,rfl⟩,?_⟩
  funext j
  cases j with
  | inl j => exact map_zero (algebraMap (𝓞 E) E)
  | inr j =>
    change algebraMap (𝓞 E) E ((1 : Matrix N N (𝓞 E)) i j) = (Pi.single i 1 : N → E) j
    by_cases h : i = j <;> simp [Pi.single_apply,Matrix.one_apply,h,eq_comm]

end
end Erdos137.Taps
#print axioms Erdos137.Taps.enters
#print axioms Erdos137.Taps.precedes
