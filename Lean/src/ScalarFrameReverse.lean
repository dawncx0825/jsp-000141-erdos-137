import ScalarFrameSpans
import ScalarFramePure

/- Reverse polarization with one blank coordinate for each row.
This variant of S §7.6 has a unimodular completion over any ring.
After decoupling all original variables, the retained rows on the
blanks are the rows of the depth-matching lemma themselves. -/
namespace Erdos137.Scalar.Frame.Reverse
open Finset Submodule NumberField Module Matrix Polar
open scoped Classical
noncomputable section

variable {E I : Type} [CommRing E] [DecidableEq I] [Fintype I]

def complete (A : Matrix I I E) : Matrix (I ⊕ I) (I ⊕ I) E :=
  fromBlocks A 1 1 0

def inverse (A : Matrix I I E) : Matrix (I ⊕ I) (I ⊕ I) E :=
  fromBlocks 0 1 1 (-A)

variable (A : Matrix I I E)

theorem reverse_unit : IsUnit (complete A) := by
  exact ⟨⟨complete A, inverse A, by simp [complete,inverse,fromBlocks_multiply,fromBlocks_one],
    by simp [complete,inverse,fromBlocks_multiply,fromBlocks_one]⟩,rfl⟩

def rows (A : Matrix I I E) := fromCols A (1 : Matrix I I E)

omit [Fintype I] in
theorem completed (i : I) : complete A (.inl i) = rows A i := by
  ext j
  cases j <;> rfl

theorem retain (v : I → E) :
    (v ᵥ* rows A) ∘ Sum.inr = v := by
  rw [rows,vecMul_fromCols,vecMul_one]
  rfl

theorem retain_injective : Function.Injective (fun v => v ᵥ* rows A) :=
  fun x y h => (retain A x).symm.trans ((congrArg (· ∘ Sum.inr) h).trans (retain A y))

theorem retain_natural {F : Type} [CommRing F] (f : E →+* F) (v : I → F) :
    (v ᵥ* ((rows A).map f)) ∘ Sum.inr = v := by
  have h : (rows A).map f = rows (A.map f) := by
    ext i j
    cases j <;> simp [rows,Matrix.one_apply]
  rw [h,retain]

end
end Erdos137.Scalar.Frame.Reverse

namespace Erdos137.Scalar.Frame.Reverse
open Finset Submodule NumberField Module Matrix Polar
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [DecidableEq I] [Fintype I] {n : ℕ}

theorem reverse_zero (A : Matrix I I E) (s : Set I) (W : Submodule E (I ⊕ I → E))
    (h : W ≤ LinearMap.ker (reserve E I)) :
    W ⊓ span E (rows A '' s) = ⊥ := by
  let L : (I → E) →ₗ[E] (I ⊕ I → E) := {
    toFun := fun v => v ᵥ* rows A
    map_add' := fun _ _ => Matrix.add_vecMul _ _ _
    map_smul' := fun _ _ => Matrix.smul_vecMul _ _ _ }
  have hs : span E (rows A '' s) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    change (Pi.single i (1:E) : I → E) ᵥ* _ = _
    simp
    rfl
  apply bot_unique
  rintro x ⟨hx,hx'⟩
  obtain ⟨v,rfl⟩ := hs hx'
  have hv : v = 0 := (retain A v).symm.trans (show reserve E I (L v) = 0 from h hx)
  exact show L v = 0 by rw [hv,map_zero]

theorem retained (A : Matrix (Fin n) (Fin n) E) (V : Submodule E (Fin n → E))
    (d : ℕ → ℝ) (hd : Antitone d) (hn : ∀ i, 0 ≤ d i) :
    ∃ (f : Fin n → Fin n → E) (w : Fin n → ℝ),
    LinearIndependent E (fun i => (f i ᵥ* rows A) ∘ Sum.inr) ∧
    (∀ i, First i ((f i ᵥ* rows A) ∘ Sum.inr) ∧ f i ∈ V ⊔ headSpace E n (birth V i) ∧
      w i = d (birth V i) ∧ d (i.val+1) ≤ w i ∧ w i ≤ d 0 ∧
      0 ≤ (w i-d (i.val+1))/2 ∧ (w i-d (i.val+1))/2 ≤ d 0/2) ∧
    (∑ i, (w i-d (i.val+1))/2) =
      (∑ j : Fin n, if pivot V j then d 0-d (j.val+1) else 0)/2 := by
  obtain ⟨f,w,hf,hg,hs⟩ := simultaneous V d hd hn
  refine ⟨f,w,by simp only [retain]; exact hf,?_,?_⟩
  · simp only [retain]
    exact hg
  simp_rw [fun i => (hg i).2.2.1]
  rw [← sum_div,pivot_sum]

end
end Erdos137.Scalar.Frame.Reverse
