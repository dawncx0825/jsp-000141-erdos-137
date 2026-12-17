import UpSheet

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

set_option maxHeartbeats 3000000 in
include hX in
theorem sheet_budget (he : 0 < ε)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) :
    let C := family hζ a.prime a.far hF X A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let d := (finrank F E:ℝ)
    ∃ k : ℕ, 0 < k ∧ ∀ Λ : ℕ → ℝ, Slow Λ → ∀ᶠ q : ℕ in atTop,
      let n := 2*(a.r*q)
      0 < n ∧ Even n ∧ ∃ z Z w : ℕ, 0 < z ∧ Z+1 = 2^z ∧ 32*(a.r*q) ≤ Z ∧
      (Z:ℝ) ≤ 32*n ∧ 0 < w ∧ 2*Z ≤ k*w ∧
      ∃ p, C.Receipts a.r q Z p ∧
      ∃ Q : Boards hζ a.prime a.far hF X Z,
      BuiltDisplay hζ a.prime a.far hF X A hd a.r q True p Q ∧ ∀ m : ℕ,
      ∃ᶠ t in atTop, (X:ℝ) < t ∧
        let S := sheet hζ a.prime a.far C (fun i => i.val) act Q a.r n w k t m
        physicalPrice hζ a.prime a.far hF X A hd Q a.r q w k t +
          S.net (2*d) (Price.differentSum hζ) + Real.log (Λ n)*S.ranks ≤
        2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
          3*ε*(2*d)*index n := by
  intro C act d
  let D : ∀ i, Fiber hζ hF i × Cell X → Fiber hζ hF i × Cell X → ℝ :=
    fun i => actualCore hζ (act i)
  obtain ⟨k,hk,hs⟩ := physical_budget a hζ hF hX A hd he hg D
  refine ⟨k,hk,fun Λ hl => ?_⟩
  filter_upwards [hs Λ hl] with q hq
  intro n
  obtain ⟨hn,hv,z,Z,w,hz,hdz,hlz,hb,hw,hk',p,hp,Q,hQ,hh⟩ := hq
  refine ⟨hn,hv,z,Z,w,hz,hdz,hlz,hb,hw,hk',p,hp,Q,hQ,fun m => ?_⟩
  apply (hh m).mono
  rintro t ⟨ht,ht'⟩
  refine ⟨ht,?_⟩
  dsimp only
  have hd' : 2*d = (finrank ℚ E:ℝ) := by
    rw [← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat]
  have hc := sheet_net hζ a.prime hg a.unramified (xge hX) a.far C (fun i => i.val) act Q
    a.r n w k t m ht.le
  have hc' := (congrArg (fun e => (sheet hζ a.prime a.far C (fun i => i.val) act Q a.r n w k t m).net
    e (Price.differentSum hζ)) hd').trans hc
  rw [hc',sheet_ranks hζ a.prime a.far C (fun i => i.val) act Q a.r n w k t m]
  exact ht'

end
end Erdos137.Up
#print axioms Erdos137.Up.sheet_budget
