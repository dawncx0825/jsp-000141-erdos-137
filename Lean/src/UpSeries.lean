import UpOrdered
import UpMeasured
import UpBands
import GeomTariffCommon

namespace Erdos137.Up
open NumberField Finset Module Erdos137.Relative Erdos137.Scalar
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M X Z : ℕ}
  [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] [DecidableEq I] (V U : I → Price.Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (n a : ℕ) (u : E) (R : I → Frame.Coordinates n I → E)
  (det rate : ℝ)

def experiment :=
  ∃ g : GraphMetric E (Frame.Coordinates n I) I,
    g.Fits (Frame.blockForm n I (Frame.split u)) n (degree E) (chargeSum E a) ∧
    ∀ (z : I → ℕ) (A : Frame.Coordinates n I → Frame.Coordinates n I → 𝓞 E),
      (∀ i, 0 < z i) → (∀ i l, IsIntegral ℤ ((z i:E)*R i l)) →
      let Q := fun v => rawGraph v (fun i => (Price.packet hζ 1 t (V i)).B/degree E) R z A
      ∀ (P : Joint.Common E) (mesh : Arrangement hζ V U fee D)
        (η : ℝ), 0 < η →
        Nonempty (Trial hζ t V fee D P.P n (Trace.profile X) U (g.scale Q z 1) det rate η)

theorem run_experiment (ht : 1 < t)
    (hr : (∑ i, (Price.packet hζ 1 t (V i)).R) =
      degree E*(n+1)*n*(Trace.profile X).R + ∑ i, (Price.packet hζ 1 t (U i)).R)
    (volume : ℝ)
    (hv : volume + (∑ i, (Price.packet hζ 1 t (U i)).C) -
        (∑ i, (Price.packet hζ 1 t (V i)).C) ≤ rate)
    (h : experiment hζ V U fee D n a u R det rate) :
    Frame.orderedTest a u X n (fun i => Price.packet hζ 1 t (V i))
      (fun i => Price.packet hζ 1 t (U i)) fee volume det R := by
  obtain ⟨P⟩ := Joint.common E
  obtain ⟨m⟩ := arrange hζ V U fee D ht
  obtain ⟨g,hg,hx⟩ := h
  refine ⟨g,hg,fun z A hz hi => ?_⟩
  exact trials_graph hζ t V fee D P.P n (Trace.profile X) U _ det rate
    deg_pos hr volume hv (hx z A hz hi P m)

end
end Erdos137.Up
#print axioms Erdos137.Up.run_experiment
