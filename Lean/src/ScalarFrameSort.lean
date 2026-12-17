import ScalarFrameGSSweep

namespace Erdos137.Scalar.Frame.Polar
open Matrix Finset NumberField
open scoped Classical
noncomputable section
variable {T R V W : Type} [Fintype T] [Fintype R] [Fintype V] [Fintype W]
  [DecidableEq T] [DecidableEq R] [DecidableEq V]

theorem norm_sub (A : Matrix R W ℂ) (e : V ≃ R) (f : T ≃ W) :
    logNorm (A.submatrix e f) = logNorm A := by
  have h : (A.submatrix e f) * (A.submatrix e f)ᴴ = (A * Aᴴ).submatrix e e := by
    ext i j
    exact Fintype.sum_equiv f _ _ fun _ => rfl
  rw [logNorm,logNorm,h,det_submatrix_equiv_self]

theorem sorted_prefix (B : Matrix T T ℂ) (A : Matrix R T ℂ) (key : T → ℕ)
    (d : ℕ) (f : R → T) (hf : Function.Injective f)
    (ht : ∀ j, key j < d ↔ j ∈ Set.range f) (he : ∀ i j, A i j = B (f i) j) :
    logNorm (Reverse.front (B.submatrix (arrange key) (arrange key))
      (depth key (arrange key) d)) = logNorm A := by
  let e := arrange key
  let l := depth key e d
  let g : R → Reverse.Before (Fintype.card T) l := fun i => ⟨e.symm (f i),by
    rw [depth_iff key e (arrange_mono key),Equiv.apply_symm_apply,ht]
    exact ⟨i,rfl⟩⟩
  have hg (i) : e (g i).val = f i := e.apply_symm_apply _
  have hb : Function.Bijective g := by
    constructor
    · intro i j h
      exact hf (by rw [← hg,← hg j,h])
    intro i
    obtain ⟨r,hr⟩ := (ht _).mp ((depth_iff key e (arrange_mono key) d i.val).mp i.property)
    exact ⟨r,Subtype.ext (e.injective ((hg r).trans hr))⟩
  let u := Equiv.ofBijective g hb
  have hs : (Reverse.front (B.submatrix e e) l).submatrix u e.symm = A := by
    ext i j
    change B (e (g i).val) (e (e.symm j)) = A i j
    rw [hg,Equiv.apply_symm_apply,he]
  exact (norm_sub _ u e.symm).symm.trans (congrArg logNorm hs)

end
end Erdos137.Scalar.Frame.Polar
