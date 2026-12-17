import UpSheetArch
import UpFrameData
import PriceDifferent
import ScalarFrameInstall

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open scoped Classical
noncomputable section

variable {X : ℕ} {ε : ℝ} {K : Type} [Field K] [NumberField K]
    (a : Choice K X ε) [NeZero a.M]
    {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [IsGalois ℚ K] [Algebra K E] [Algebra F E] [IsGalois ℚ E] [IsGalois F E]
    [IsTotallyComplex E] [IsTotallyReal F] {ζ : E} (hζ : IsPrimitiveRoot ζ a.M)
    (hF : finrank ℚ F = 2) (hX : 9 ≤ X)
    (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)


set_option maxHeartbeats 3000000
include hX in
theorem select_sheet (he : 0 < ε) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) :
    let C := family hζ a.prime a.far hF X A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let d := (finrank F E:ℝ)
    let D := OAI.NumberTheory.ABC.logRootDiscriminant E
    let T := Trace.profile X
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ q : ℕ in atTop,
      let n := 2*(a.r*q)
      0 < n ∧ Even n ∧ ∃ z Z w : ℕ, 0 < z ∧ Z+1 = 2^z ∧ 32*(a.r*q) ≤ Z ∧
      2*Z ≤ k*w ∧ ∃ p, ∃ Q : Boards hζ a.prime a.far hF X Z,
      BuiltDisplay hζ a.prime a.far hF X A hd a.r q True p Q ∧
      ∃ᶠ t in atTop, (X:ℝ) < t ∧
        let S := sheet hζ a.prime a.far C (fun i => i.val) act Q a.r n w k t
          (smallLeaves (Bool × Cell X) Z)
        S.ranks = 2*d*(n+1)*n*T.R + ∑ j, (S.f j).R ∧
        (∑ i, (S.p i).Q) = (2*d*(n+1)*n^2*T.Q + d*index n*orderMass/2) + ∑ j, (S.f j).Q ∧
        ∀ L : ℝ, errors (2*d) D S.p S.f S.leaf (2*d*(n+1)*n^2*T.A + index n/2*edgeVolume F E)
          (L + Real.log (Frame.budget C a.r k n)*S.ranks) L ≤ 3*ε*(2*d)*index n := by
  intro C act d D T
  obtain ⟨k,hk,H⟩ := sheet_budget a hζ hF hX A hd he hg
  refine ⟨k,hk,?_⟩
  filter_upwards [H _ (Frame.budget_slow C a.r k)] with q hq
  intro n
  obtain ⟨hn,hv,z,Z,w,hz,hdz,hlz,_,_,hw,p,_,Q,hQ,h⟩ := hq
  let m := smallLeaves (Bool × Cell X) Z
  refine ⟨hn,hv,z,Z,w,hz,hdz,hlz,hw,p,Q,hQ,?_⟩
  apply (h m).mono
  rintro t ⟨ht,hp⟩
  have hm := sheet_moments hQ.display w k hw t ht.le hX m
  refine ⟨ht,hm.1,hm.2,fun L => ?_⟩
  have he' := sheet_error hQ.display w k hw t ht.le a.odd (by omega) m
    (Price.differentSum hζ) (2*d) (Frame.budget C a.r k n)
    (2*d*(n+1)*n^2*T.A + index n/2*edgeVolume F E)
    L L (3*ε*(2*d)*index n) 0 hp (by simp)
  rw [Price.different_total hζ a.prime hg a.unramified,add_zero] at he'
  exact he'

end
end Erdos137.Up
#print axioms Erdos137.Up.select_sheet
