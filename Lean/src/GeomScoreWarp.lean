import GeomScore
import GeomSpecialize

/- Insert D after all algebraic approximation of the coefficients.
   Only preservation of the permitted support is required. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal.Gauss MvPolynomial
open scoped Classical
variable {α A B : Type} [CommRing A] [CommRing B]
  {w : α → ℝ} {s M : ℝ} {P : MvPolynomial α A} {Q : MvPolynomial α B}

def shiftWeight (w : α → ℝ) (M : ℝ) : Option α → ℝ := fun x => x.elim (-M) w

def warp (P : MvPolynomial α A) : MvPolynomial (Option α) A :=
  (1 - X none) * rename some P

theorem High.preserve (hp : High w s P) (h : Q.support ⊆ P.support) : High w s Q :=
  fun _ he => hp _ (h he)

theorem High.lift (hp : High w s P) (M : ℝ) :
    High (shiftWeight w M) s (rename some P) := by
  intro e he
  rw [support_rename_of_injective (Option.some_injective α)] at he
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
  refine (hp _ hd).trans_eq ?_
  change d.sum (fun i n => (n : ℝ) * w i) =
    (Finsupp.mapDomain some d).sum (fun i n => (n : ℝ) * shiftWeight w M i)
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

theorem High.warp [Fintype α] (hp : High w s P) (hM : 0 ≤ M) :
    High (shiftWeight w M) (s-M) (Relative.warp P) := by
  have h : High (shiftWeight w M) (-M) (1 - X none : MvPolynomial (Option α) A) := by
    refine High.sub ?_ (High.var none)
    simpa only [map_one] using (High.const (w := shiftWeight w M) (1 : A)).weaken
      (neg_nonpos.mpr hM)
  rw [sub_eq_add_neg, add_comm s]
  exact h.mul (hp.lift M)

theorem warp_spec {K : Type} [Field K] (P : MvPolynomial α K) :
    Newton.specialize (warp P) = 0 := by
  simp [warp, Newton.specialize, Newton.coord]

end Erdos137.Relative
#print axioms Erdos137.Relative.High.warp
