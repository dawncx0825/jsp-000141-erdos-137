import ScalarCyclotomic

namespace Erdos137.Scalar.Sink.Cyclotomic
open NumberField Erdos137.Relative
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)

def repr (g : Gal(E/ℚ)) : (ZMod M)ˣ :=
  if side hζ g then hζ.autToPow ℚ g else -(hζ.autToPow ℚ g)

theorem repr_value (hm : 1 < M) (g : Gal(E/ℚ)) :
    ((repr hζ g : ZMod M).val) = (group hζ g).val := by
  have h := (bounds hζ hm g).1
  have hn : (hζ.autToPow ℚ g : ZMod M) ≠ 0 := ZMod.val_pos.mp h
  unfold repr group side
  split
  · rename_i hp
    exact (min_eq_left (of_decide_eq_true hp).le).symm
  · rename_i hp
    rw [Units.val_neg,ZMod.neg_val,ite_eq_right hn]
    exact (min_eq_right (le_of_not_gt (fun hh => hp (decide_eq_true hh)))).symm

abbrev Clusters := ↥(Set.range (repr hζ))

def owner (g : Gal(E/ℚ)) : Clusters hζ := ⟨repr hζ g,g,rfl⟩

instance : Nonempty (Clusters hζ) := ⟨owner hζ 1⟩

theorem owner_iff (hm : 1 < M) (g k : Gal(E/ℚ)) :
    owner hζ g = owner hζ k ↔ group hζ g = group hζ k := by
  constructor
  · intro h
    apply Fin.ext
    rw [← repr_value hζ hm,← repr_value hζ hm]
    have h' : repr hζ g = repr hζ k := congrArg Subtype.val h
    rw [h']
  · intro h
    apply Subtype.ext
    apply Units.ext
    apply ZMod.val_injective
    exact (repr_value hζ hm g).trans ((congrArg Fin.val h).trans (repr_value hζ hm k).symm)

theorem owner_conj (hm : 1 < M) (ho : M%2 = 1) {φ : E →+* ℂ}
    {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c) (g : Gal(E/ℚ)) :
    owner hζ (c*g) = owner hζ g ∧ side hζ (c*g) ≠ side hζ g :=
  ⟨(owner_iff hζ hm _ _).mpr (exchange hζ hm ho hc g).1,(exchange hζ hm ho hc g).2⟩

end
end Erdos137.Scalar.Sink.Cyclotomic
