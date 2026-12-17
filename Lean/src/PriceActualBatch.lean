import PriceLocalBatch
import PriceScaled
namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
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
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



open MeasureTheory
variable {γ : Type} [Fintype γ] [DecidableEq γ]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K E]
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hgood : Up.good K M)

set_option maxHeartbeats 2600000 in
include d hw ht hg hgood in
theorem actual_batch (l : ℕ)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) {D₀ : LocalPair F E w₀.resPrime} {b : 𝓞 F} {f : Erdos364.Relative.Flag F}
    (hb : b^2 = 3) (hfit : f.Fits b w₀ (fun i => (z i:E))) (S : Selected w₀ D₀ z f)
    (hX : 9 ≤ (X:ℝ)) {η : ℝ} (hη : 0 < η)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (he : Function.Injective e) (hc : ∀ i, ((c i:𝓞 E):E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = ((c i:𝓞 E):E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L

    let D := levelsFor X t w₀.resPrime
    let g := fun y => S.realRate hζ V U X t n D y + index n * finrank F E * rowRate w₀ a y
    let g₀ := scaledDet (hu:=hu) P l act (fun i => packet hζ 1 t (V i)) c w₀
    ∀ μ : Mesh t, (∀ i σ, knots 1 t (U i σ) ⊆ μ.s) →
    (∀ i σ y, 0 < y → (cutVal t σ y (U i) : ℝ) = observe t (U i) σ y) →
    (∀ i σ y, 0 < y → (cutVal t σ y (V i) : ℝ) = observe t (V i) σ y) →
    IntervalIntegrable g volume (1/(w₀.resPrime.val:ℝ)) 1 →
    LocalBatch w₀ X V U f G e o D₀.Q μ
      ((∫ y in 1/(w₀.resPrime.val:ℝ)..1, g y) - g₀ - η) := by
  intro C act n V U m L o D g g₀ μ hk hn hn' hi
  have hx : 1 ≤ X := by exact_mod_cast (show (1:ℝ) ≤ X by linarith)
  have ht' : 1 ≤ t := (show 1 ≤ (X:ℝ) by exact_mod_cast hx).trans ht
  have hd' : Nat.log w₀.resPrime.val X ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hs := scaledDet_eval (hu:=hu) P l act V c w₀ (fun i => packet hζ 1 t (V i))
    hx ht' hd' (levelsFor_rows ..) (fun _ => rfl) hn'
  have hsub := (show Shift.Pair.Eval (1/(w₀.resPrime.val:ℝ)) 1 g
    (∫ y in 1/(w₀.resPrime.val:ℝ)..1, g y) from ⟨hi,rfl⟩).sub hs
  have heq : (∫ y in 1/(w₀.resPrime.val:ℝ)..1, g y) - g₀ = _ := hsub.val.symm
  rw [heq]
  apply local_batch hF w₀ X V U f G e o D₀.Q he hX μ hk hn _ hsub.int _ hη
  intro y hy hy' ε hε
  obtain ⟨ω,hω,hω',hh⟩ := shared_actual_bonus (hu:=hu) d hw ht P hg hgood l hy hy' z hz ha hA
    w₀ D (le_max_left ..) hb hfit S hX hε c G e he hc hG
  exact ⟨ω,hω,hω',(hh.shared_rebate ((div_nonneg f.w_nonneg hy.le).trans hω.le)).shared_paced⟩

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.actual_batch
