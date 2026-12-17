import ScalarFrameOrder
import ScalarFrameQuot

namespace Erdos137.Scalar.Frame
open Matrix NumberField Finset Erdos137.Relative Erdos137.Up
open scoped Classical
noncomputable section
variable {I N M : Type} [Fintype I] [Fintype N] [Fintype M]
  [DecidableEq I] [DecidableEq N] [DecidableEq M]

omit [Fintype I] [Fintype N] in
theorem pure_map {S T : Type} [CommRing S] [CommRing T] (L : I → N → S) (f : S →+* T) :
    (pureMatrix L).map f = pureMatrix (fun i j => f (L i j)) := by
  ext i j
  cases i <;> cases j <;> simp [pureMatrix,Matrix.one_apply]

omit [Fintype I] [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M] in
theorem testing_blocks (R : Matrix I N ℂ) (U : Matrix M N ℂ) :
    testingRows R U = fromBlocks 1 (-R) 0 U := by
  ext i j
  cases i <;> cases j <;> rfl

variable {E : Type} [Field E] [NumberField E]
    (v : InfinitePlace E) (b : I → ℝ) (R : I → N → E) (z : I → ℕ)
    (A : N → N → 𝓞 E) (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j))

theorem priced_blocks (U : Matrix M N ℂ) :
    pricedTest (widths N b) (weightedRows v b R z A hi) U =
    fromBlocks (widths N b) (-Matrix.of fun i j => v.embedding (graphField R z A hi i j))
      0 U := by
  have h := diff_eq v b R z A hi
  rw [diffRows,mul_fromCols] at h
  have he : widths N b * (-weightedRows v b R z A hi) =
      -Matrix.of (fun i j => v.embedding (graphField R z A hi i j)) := by
    ext i j
    exact congrArg (fun T => T i (.inr j)) h
  rw [pricedTest,testing_blocks,fromBlocks_multiply,he]
  simp

theorem priced_full :
    pricedTest (widths N b) (weightedRows v b R z A hi) (1 : Matrix N N ℂ) =
    (pureMatrix (graphRows R z A hi)).map
      (v.embedding.comp (algebraMap (𝓞 E) E)) *
      fromBlocks (widths N b) 0 0 (1 : Matrix N N ℂ) := by
  rw [priced_blocks,pure_map,pureMatrix,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rfl

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price Erdos137.Shift
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) (hx : 1 ≤ (X:ℝ))
  {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

set_option maxHeartbeats 3000000 in
include d hw ht hx in
theorem measured_prediction (l a₀ : ℕ) (j₀ : FinitePlace E → Fin 12) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    let o := sequence (hu:=hu) P
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i:E)*rows P l i j)), (∀ i, 0 < z i) → ∀ (W : ℝ) (h : Option J → ℝ),
    let b := fun i => (packet hζ 1 t (V i)).B / (finrank ℚ E : ℝ)
    let s := scheduled hu a₀ j₀ n o
    purePred n (finrank ℚ E) (measuredScale n b (rows P l) z B hi s)
      (pureBeta a.m (Fintype.card (Parts X Z)) o (graphField (rows P l) z B hi)
        (fun σ x => graphOrder (fun i => a.orders i σ x))) W h =
      predict n (finrank ℚ E) (Trace.profile X) (fun j => packet hζ 1 t (U j))
        (s.scale (fun v => rawGraph v b (rows P l) z B) z 1) W h := by
  intro C act n V U J o fee D a z B hi hz W h b s
  exact measured_pred hu a₀ j₀ n o b (rows P l) z B hi _ _
    (pure_beta (hu:=hu) d hw ht hx P l fee D a z B hi hz) W h

end
end Erdos137.Scalar.Frame
