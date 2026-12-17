import UpChebRequests
import UpConclusion
namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

open Erdos364.Relative
def CalibrationRoute : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois ℚ K] [IsTotallyComplex K] [IsTotallyReal F]
    [IsGalois F K] {r : 𝓞 F} (hr : r^2=3) (hF : finrank ℚ F = 2)
    (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    (s : Finset (FinitePlace K)),
    (∀ v : FinitePlace K, v ∉ s → v q ≤ 1) →
    (∀ x : Fin 2 → K, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag a r hr q i v).Fits r v x) →
    StableBase F a q i →
    ∀ (X : ℕ), 9 ≤ X → ∀ (ε : ℝ), 0 < ε →
    ∀ (c : Choice K X ε) [NeZero c.M]
      {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
      (ζ : E) (hζ : IsPrimitiveRoot ζ c.M), IntermediateField.adjoin K ({ζ} : Set E) = ⊤ →
    letI : DecidableEq (Clusters hζ) := Classical.typeDecidableEq _
    let u := algebraMap F E (r:F)
    let y := algebraMap K E q
    let C := family hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y)
    let act := fun j (b : C.J j) => baseEquiv hF ((C.slice j).label b)
    ∀ k b z Z w : ℕ, 0 < k → 0 < 2*(c.r*b) → 0 < z → Z+1=2^z →
      32*(c.r*b) ≤ Z → 2*Z ≤ k*w →
      ∀ p, ∀ Q : Boards hζ c.prime c.far hF X Z,
        BuiltDisplay hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y) c.r b True p Q →
      ∀ t : ℝ, (X:ℝ) < t →
      let n := 2*(c.r*b)
      let S := sheet hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
        (smallLeaves (Bool × Cell X) Z)
      ∀ P : Frame.Layout (Z:=Z) (Y:=(X:ℝ)) (h:=fun i : Clusters hζ => i.val)
        (hm:=c.prime) (hf:=c.far) C Q c.r b w k t
        (Frame.mainMeter n u) (Frame.mainMeter_det (topRoot (E:=E) hr) n),
      let R := entry hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      let W := exitRow hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      prepareRuns hr a q i hζ (Y:=X) (Z:=Z) R W t S.leaf (c.r*b) (Frame.sequence (hu:=topRoot (E:=E) hr) P)
        (Frame.rows P) (Frame.total (hu:=topRoot (E:=E) hr) P) s


set_option maxHeartbeats 2200000 in
theorem trials_of_calibration (h : CalibrationRoute) : TrialRoute := by
  intro F K _ _ _ _ _ _ _ _ _ r hr hF a q i s hs hf stable X hX ε hε c _ E _ _ _ _ _ _ _ _ ζ hζ hg u y C act
  intro k b z Z w hk hn hz hdz hlz hw p Q hQ t ht n S P V W
  letI : DecidableEq (Clusters hζ) := Classical.typeDecidableEq _
  have hc := h hr hF a q i s hs hf stable X hX ε hε c ζ hζ hg k b z Z w hk hn hz hdz hlz hw p Q hQ t ht P
  have ht' : 1 ≤ t := (show (1:ℝ) ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega)).trans ht.le
  refine requests_of_runs hr a q i hζ V W t S.leaf (c.r*b)
    (Frame.sequence (hu:=topRoot (E:=E) hr) P) (Frame.rows P) (Frame.total (hu:=topRoot (E:=E) hr) P)
    hF stable s ht' hX hn ?_ hc
  intro leaves zz hzz l dd H hi hd A
  convert Erdos137.Taps.Panel.execution (hu:=topRoot (E:=E) hr)
    hQ.display hw ht.le P l hX zz hzz (fun _ => rfl) dd H hi hd S.leaf leaves A using 3 <;> first | rfl | apply Subsingleton.elim

end
end Erdos137.Up

namespace Erdos137
open Finset
theorem negative_of_calibration (h : Up.CalibrationRoute) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) :=
  negative_of_trials (Up.trials_of_calibration h)

end Erdos137
#print axioms Erdos137.Up.trials_of_calibration
#print axioms Erdos137.negative_of_calibration
