import UpChebRealPacking
import UpChebRealFiller

namespace Erdos137.PrimeSplit.Pattern
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Filter Real
open Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {G : ℕ}
    {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j)) {R : ℝ} (hr : 0 < R) (hs : ∀ j i, (A j).start i < R)
    (j : J) {F : Type} [Fintype F] (w : F → ℝ)

theorem coverage
    (hp : log v.resPrime.val = R + (∑ k, (A j).len k) + ∑ i, w i)
    (n : ℕ) (e : Fin n ≃ Slots (F:=F) A j) :
    ∃ b : F → ℝ, ∀ (c : ℝ) (D : Fin n → Band),
      (∀ i, (D i).len = lengths A hr hs j w (e i)) →
      (∀ i, Hits (log v.resPrime.val) (eps G / 10)
        (log (D i).lo - (c + locations (R:=R) A j b (e i)))) →
      (∀ r : ℝ, 0 < r → ∃ (i : Fin n) (m : ℤ), (v.resPrime.val:ℝ)^m*r ∈ padded G (D i)) ∧
      (∑ i, (padded G (D i)).len) = log v.resPrime.val + n * (2*eps G) := by
  obtain ⟨b,hb⟩ := assemble A hr hs j w hp
  refine ⟨b,?_⟩
  intro c D hd hg
  constructor
  · refine tile_cover (v:=v) D (fun i => c + locations (R:=R) A j b (e i)) c hg ?_
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,h₁,h₂⟩ := hb (x-c) ⟨by linarith,by linarith⟩
    refine ⟨e.symm i,?_⟩
    rw [hd,e.apply_symm_apply]
    constructor <;> linarith
  · simp only [padded_len,hd,sum_add_distrib,sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [Equiv.sum_comp e (lengths A hr hs j w),lengths_total,hp]

end
end Erdos137.PrimeSplit.Pattern
#print axioms Erdos137.PrimeSplit.Pattern.coverage
