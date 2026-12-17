import ScalarFrameBlockJet

namespace Erdos137.Scalar.Frame.Polar
open Finset Submodule NumberField Module Clear
open scoped Classical
noncomputable section
variable {E I N J : Type} [Field E] [NumberField E] [DecidableEq I] [DecidableEq N]
  [DecidableEq J] [Fintype I] [Fintype J] {n : ℕ}

def outerOrder (N : Type) (q : I → ℕ) : I ⊕ N → ℕ := Sum.elim q (fun _ => 0)

def pureKey (I : Type) (n : ℕ) (o : Option J → ℕ) : I ⊕ Coordinates n J → ℕ :=
  Sum.elim (fun _ => 0) (fun j => o (part j) + 1)

omit [Fintype I] in
theorem outer_span (q : I → ℕ) (k : ℕ) :
    fieldSpan (selectors E (outerOrder N q) (k+1)) = markedRows E N q (k+1) := by
  unfold fieldSpan markedRows selectors
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨⟨i,h⟩,rfl⟩,rfl⟩
    cases i with
    | inl i =>
      refine ⟨⟨i,h⟩,?_⟩
      ext j
      by_cases hj : j = Sum.inl i <;> simp [liftRows,xcoord,hj]
    | inr i => exact (Nat.not_succ_le_zero k h).elim
  rintro ⟨i,rfl⟩
  refine ⟨_,⟨⟨.inl i.val,i.property⟩,rfl⟩,?_⟩
  ext j
  by_cases hj : j = Sum.inl i.val <;> simp [liftRows,xcoord,hj]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem key_lt (o : Option J → ℕ) (t : ℕ) :
    {i | pureKey I n o i < t+1} = priorTest o t := by
  ext i
  cases i <;> simp [pureKey,priorTest]

variable (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)

def coeRows (L : I → N → 𝓞 E) (i : I) (j : N) : E := L i j

theorem section_span (t : ℕ) :
    fieldSpan (pureMatrix L '' {i | pureKey I n o i < t+1}) =
    pureSpace (coeRows L) (flagBelow E (n+1) o t) := by
  erw [key_lt,fieldSpan,Set.image_image,← prefix_rows]
  have h : (fun i => liftRows (algebraMap (𝓞 E) E) (pureMatrix L i)) =
      (pureMatrix (coeRows L) : (I ⊕ Coordinates n J) → (I ⊕ Coordinates n J) → E) := by
    exact pure_map L (algebraMap (𝓞 E) E)
  erw [h]

theorem section_dim (q : I → ℕ) (k t : ℕ) :
    sectionDim (pureMatrix L) (pureKey I n o)
        (selectors E (outerOrder (Coordinates n J) q) (k+1)) (t+1) =
      (finrank E (↥(markedRows E (Coordinates n J) q (k+1) ⊓
         pureSpace (coeRows L) (flagBelow E (n+1) o t))):ℝ) := by
  erw [sectionDim,outer_span,section_span]

theorem block_jets (q : I → ℕ) (m : ℕ) (b : Option J) :
    let key := pureKey I n o
    let e := arrange key
    (∑ i, if key (e i) = o b+1 then pivotSum (fun j => pureMatrix L (e j))
        (selectors E (outerOrder (Coordinates n J) q)) m i else 0) =
      ∑ k ∈ Finset.range m, pureAt n (coeRows L) q (k+1) o b := by
  intro key e
  rw [grouped_sum (pureMatrix L) key e (arrange_mono key)]
  exact sum_congr rfl fun k _ =>
    congrArg₂ (· - ·) (section_dim L o q k (o b+1)) (section_dim L o q k (o b))

end
end Erdos137.Scalar.Frame.Polar
