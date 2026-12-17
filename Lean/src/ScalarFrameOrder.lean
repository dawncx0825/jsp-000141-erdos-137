import ScalarFramePure

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix
open scoped Classical
noncomputable section
variable {E I N J : Type} [Field E] [Fintype I] [Fintype N] [Fintype J]
  [DecidableEq I] [DecidableEq N] [DecidableEq J] {n : ℕ}

def pureMatrix {S : Type} [CommRing S] (L : I → N → S) : Matrix (I ⊕ N) (I ⊕ N) S :=
  fromBlocks 1 (-Matrix.of L) 0 1

theorem pure_det {S : Type} [CommRing S] (L : I → N → S) :
    (pureMatrix L).det = 1 := by
  rw [pureMatrix,det_fromBlocks_zero₂₁,det_one,det_one,one_mul]

theorem pure_unit {S : Type} [CommRing S] (L : I → N → S) :
    IsUnit (pureMatrix L) := by
  rw [isUnit_iff_isUnit_det,pure_det]
  exact isUnit_one

omit [Fintype I] [Fintype N] in
theorem pure_left (L : I → N → E) (i : I) :
    pureMatrix L (.inl i) = diffForm L i := by
  ext j
  cases j with
  | inl j =>
    change (1 : Matrix I I E) i j = _
    by_cases h : i = j <;> simp [diffForm,ycoord,xcoord,Matrix.one_apply,h,eq_comm]
  | inr j =>
    change -L i j = _
    simp [diffForm,ycoord,xcoord]

omit [Fintype I] [Fintype N] in
theorem pure_right (L : I → N → E) (i : N) :
    pureMatrix L (.inr i) = ycoord (Pi.single i (1:E)) := by
  ext j
  cases j with
  | inl j => rfl
  | inr j =>
    change (1 : Matrix N N E) i j = (Pi.single i (1:E) : N → E) j
    by_cases h : i = j <;> simp [Matrix.one_apply,h,eq_comm]

def priorTest (o : Option J → ℕ) (T : ℕ) : Set (I ⊕ Coordinates n J) :=
  {a | Sum.elim (fun _ => True) (fun j => o (part j) < T) a}

variable (L : I → Coordinates n J → E) (o : Option J → ℕ) (T : ℕ)

omit [Fintype J] in
theorem slot_mem (b : Coordinates n J) (hb : o (part b) < T) :
    Pi.single b (1:E) ∈ flagBelow E (n+1) o T := by
  intro j hj
  change (Pi.single b (1:E) : Coordinates n J → E) j = 0
  exact Pi.single_eq_of_ne (show j ≠ b from fun w => (not_le.mpr hb) (w ▸ hj)) _

theorem prefix_rows :
    Submodule.span E ((pureMatrix L) '' priorTest o T) =
      pureSpace L (flagBelow E (n+1) o T) := by
  rw [pure_eq]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,hi,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,(pure_left L i).symm⟩
    | inr j => exact Or.inr ⟨_,slot_mem o T j hi,(pure_right L j).symm⟩
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨v,hv,rfl⟩)
  · exact Submodule.subset_span ⟨.inl i,show True from trivial,pure_left L i⟩
  have hsum : ycoord (I:=I) v = ∑ j : Coordinates n J, v j • pureMatrix L (.inr j) := by
    ext i
    rw [Finset.sum_apply]
    cases i with
    | inl i => simp [pure_right,ycoord]
    | inr i =>
      rw [sum_eq_single i]
      · simp [pure_right,ycoord]
      · intro j _ hj
        simp [pure_right,ycoord,Pi.single_eq_of_ne hj.symm]
      simp
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  rcases lt_or_ge (o (part i)) T with h|h
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i,h,rfl⟩)
  have hz : v i = 0 := hv i h
  rw [hz,zero_smul]
  exact Submodule.zero_mem _

end
end Erdos137.Scalar.Frame
