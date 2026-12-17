import ScalarFrameMain

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real Filter Topology
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} (hu : u^2=3) (a : ℕ) (j : FinitePlace E → Fin 12)
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

variable {J : Type} [Fintype J] [DecidableEq J]

def orderedTest (a : ℕ) (u : E) (X n : ℕ) (p f : J → Profile) (leaf : J → ℝ) (V D : ℝ) (R : J → Coordinates n J → E) :=
  ∃ g : GraphMetric E (Coordinates n J) J,
    g.Fits (blockForm n J (split u)) n (degree E) (chargeSum E a) ∧
    ∀ (z : J → ℕ) (A : Coordinates n J → Coordinates n J → 𝓞 E), (∀ i, 0 < z i) →
      (∀ i l, IsIntegral ℤ ((z i:E)*R i l)) →
      let Q' := fun v => rawGraph v (fun i => (p i).B/degree E) R z A
      let s := g.scale Q' z 1
      GraphTests (V + ∑ i, (f i).C) s.flags (graphDet D p s)
        (graphBlocks n (degree E) (Trace.profile X) f s)
        (∑ i, leaf i) (∑ i, (p i).C) (∑ i, (p i).R)

variable [IsTotallyComplex E]

set_option maxHeartbeats 1000000 in
theorem compare_ordered (p f : Inputs F r (2*(r*q)) k → Profile)
    (leaf : Inputs F r (2*(r*q)) k → ℝ) (V L : ℝ) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 L))
    (hr : let n := 2*(r*q)
          (∑ i, (p i).R) = degree E*(n+1)*n*(Trace.profile X).R + ∑ i, (f i).R)
    (ht : ∀ᶠ l in atTop, orderedTest (u:=u) a X (2*(r*q)) p f leaf V (D l) (rows P l)) :
    let n := 2*(r*q)
    let e := degree E
    let T := Trace.profile X
    V + (∑ i, (f i).C) ≤ n*T.R*(e*(n+1)*n*T.B - e*gram n) +
      (∑ i, (f i).B*(f i).R/e) + e*(index n * chargeSum E a) +
      (∑ i, (p i).bill e (leaf i)) + (L + log (budget F r k n) * ∑ i, (p i).R) := by
  intro n e T
  refine ge_of_tendsto ((hD.add_const _).const_add _) ?_
  filter_upwards [rows_frame hu P,ht] with l hl hlt
  obtain ⟨g,hg,hgt⟩ := hlt
  exact comparisonOfTests n e (budget F r k n) (D l) (chargeSum E a) V T p f leaf (rows P l)
    _ _ (zero_lt_one.trans_le (growth_ge ..)) (block_ne n _ _ (split_one hu)) hl
    hg hr hgt

end
end Erdos137.Scalar.Frame

#print axioms Erdos137.Scalar.Frame.compare_ordered

