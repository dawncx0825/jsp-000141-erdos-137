import UpChebEdgeData

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open OAI.NumberTheory.Beal.Jets Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "r₂" => (rk+rk)
local notation "r₄" => (r₂+r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
  (p : Fin G) (s : σ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

set_option maxHeartbeats 1800000
variable {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
  [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H δ a : ℝ}
  {A₁ : Env Y₁} {A₂ : Env Y₂}
open Real

variable [Fintype σ] [Nonempty σ]

/-- The score extension for the lower estimate is constructed here. The remaining
numeric inputs are the cost sweep and the three shifts of the unaltered rows. -/
theorem Split.pair_marked [NeZero r₂] {u₀ : Fin r₄}
    (F : σ → Split E Λ A₁ A₂ b p u₀) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    (L : σ → Factor E r₂) (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x) (hf : ∀ i, P (x.basal p i).history = (F i).packets)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : exp (3*a^3) ≤ B) (hb : 0 < b) (hw : ∀ i, 0 < (F i).ω)
    (hL : ∀ i, IsUnit (L i)) (hbound : ∀ i (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L i j l:E)‖ ≤ exp (a^2))
    (hD₀ : |D₀| ≤ a^2) (hbase : ∀ j, |(b₀) j| ≤ a^2)
    (q : σ → Fin r₂ → ℕ) (hq : ∀ i j, (q i j:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3)))
    (hc : ∀ i, (F i).Shared (F s))
    (B₀ : Λ → ℝ) (u err ξ : ℝ) (he : err ≤ ξ)
    (ht : (r₂:ℕ)*(H*(Module.finrank ℚ E*δ)) ≤ ξ/2) :
    let g := fun i l => rowRate (L i) (sz) ((C).offset p (k l))
    let jets := fun i (_ : Λ) => physicalJet A.m q₀ N₀ e (L i)
    let Q := fun i j => (Module.finrank ℚ E:ℝ) * Real.log (q i j)
    let y := (F s).rightPay W x D₁
    (∀ R : σ → Factor E r₂, (∀ i, (R i).IsLowerTriangular) →
      (∀ i j, R i j j = q i j) → (∀ i, (R i).det ≠ 0) →
      (∀ i (τ : E →ₐ[ℚ] ℂ) j l, ‖τ ((R i*L i) j l:E)‖ ≤ exp (3*a^3)) →
      ∀ l, y (H/2+u) l - (u*B₀ l -
        (𝔼 i, extraBill H (innerPoint r₂ H) (jets i l) (Q i))/2 + err) ≤
        (𝔼 i, (F i).frontPay W x D₁ H (L i) (R i) l)/2 +
        (𝔼 i, (F i).rearPay W x D₁ H (L i) (R i) l)/2 -
        (𝔼 i, (F i).leftMid W x D₁ H l)) →
    (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
      (H/2)*(∑ j, (g i l j-jets i l j))| ≤ ξ/2) →
    (∀ l, |y (H/2+u) l - y 0 l - (H/2+u)*B₀ l| ≤ ξ/2) →
    (∀ l, |y H l - y 0 l - H*B₀ l| ≤ ξ) →
    Nonempty (PairData g jets (fun i => (F i).gain W x D₁ H (L i) (innerPoint r₂ H))
      (Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0) H ξ) := by
  intro g jets Q y hs hm hy hrise
  choose R lower diag det small ext using fun i =>
    Split.rear_marked A e D₀ J₀ r hr p i (F i) P W k x D₁ (L i) hδ ha hx (hf i) hD hH
      hB hb (hw i) (hL i) (hbound i) hD₀ hbase (q i) (hq i)
  exact Split.paired W x D₁ H F s L R g jets Q B₀ _ u err _ ξ hc he ht
    (hs R lower diag det small) hm hy hrise ext

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.pair_marked
