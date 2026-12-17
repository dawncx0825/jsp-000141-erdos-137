import UpGraphCase
namespace Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Relative Erdos137.Shift.Band Sink
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real Filter Topology
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} (hu : u^2=3) (a : ℕ) (j : FinitePlace E → Fin 12)
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))


variable [IsGalois ℚ E] [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  (act : ∀ i, F.J i → Gal(E/ℚ)) (m : ℕ)

theorem use_rows (V : ℝ)
    (hrows :
      let n := 2*(r*q)
      let R := Up.entry hζ hm hf F h act Q r n w k t
      let W := Up.exitRow hζ hm hf F h act Q r n w k t
      let S := Up.sheet hζ hm hf F h act Q r n w k t m
      ∀ᶠ l in atTop, orderedTest a u X n (fun i => Price.packet hζ 1 t (R i))
        (fun i => Price.packet hζ 1 t (W i)) S.leaf V (total (hu:=hu) P l) (rows P l)) :
    onLayout hu a P (Up.sheet hζ hm hf F h act Q r (2*(r*q)) w k t m) V :=
  hrows

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.use_rows
