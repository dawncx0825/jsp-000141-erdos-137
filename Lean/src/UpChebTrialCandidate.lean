import UpChebTrialMarked
import UpJetRatePair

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

set_option maxHeartbeats 4000000
variable {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
  [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H δ a : ℝ}
  {A₁ : Env Y₁} {A₂ : Env Y₂}
open Real

variable [Fintype σ] [Nonempty σ]


local notation "T₀" => J₀.U.filter (fun k => k.1 = p)
local notation "ask₀" => fun _ : Fin G × σ => meshOrder A.m q₀ e
local notation "u₁" => ((Fintype.card σ:ℝ)⁻¹ * (H/2))


/-- All new and old emissions and the digit decomposition here come from
the same physical packet. The extension uses the original Plan cost. -/
theorem Trial.candidate [NeZero r₂] [NeZero b]
  {u₀ : Fin r₄} {top cap : ℝ}
  (P : History G σ → Packets E Λ G r₄ b)
  (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
  (m : SweepScale (C) k B top cap)
  (R : ∀ i : σ, RawPacket (C) k P m (x.basal p i).history)
  (V₁ : ∀ i, Trial.Blocks p u₀ A₁ A₂ (R i))

    (cuts : ∀ i, (P (x.basal p i).history).c = (P (x.basal p s).history).c)
    (equal : ∀ i u d y, (V₁ i).blank u d y = (V₁ s).blank u d y)
    (tests : ∀ i, (V₁ i).T = (V₁ s).T)
    (htop : D₁+G*H+H ≤ top)
    (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : exp (3*a^3) ≤ B)
    (hlarge : exp (a^2) ≤ B)
    (hD₀ : |D₀| ≤ a^2) (hbase : ∀ j, |(b₀) j| ≤ a^2)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3)))
    (hor : ∀ j, Half.Orbit m.v ρ (k j))
    (noise : Half.noise m.v ρ N₀ ≤ m.noise)
    (ξ : ℝ) (he : u₁ * (r₂:ℕ) * overhead E ≤ ξ)
    (ht : (r₂:ℕ)*(H*(Module.finrank ℚ E*δ)) ≤ ξ/2)
    (hξ : 0 ≤ ξ) {η ϵ : ℝ} (small : (r₄:ℕ)*(η+ϵ) ≤ ξ/2)
    (sel : ∀ ε Δ, Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x ε Δ →
        (𝔼 l, Δ l) ≤ ((r₄:ℕ):ℝ)*(η+ϵ) + ε) :
    let y := (V₁ s).split.rightPay W x D₁
    let B₀ := fun l => ((r₂:ℕ):ℝ)*(C).offset p (k l)
    (∀ i l, |(V₁ i).split.leftMid W x D₁ H l - (V₁ i).split.leftPay W x D₁ l -
      (H/2)*(B₀ l - rk*(Module.finrank ℚ E:ℝ)*D₀)| ≤ ξ/2) →
    (∀ l, |y (H/2+u₁) l - y 0 l - (H/2+u₁)*B₀ l| ≤ ξ/2) →
    (∀ l, |y H l - y 0 l - H*B₀ l| ≤ ξ) →
    ∃ i : σ, ∀ L : Factor E r₂,
      IsUnit L ∧ (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l:E)‖ ≤ exp (a^2)) →
      ∀ h ∈ orderedBox r₂ H,
      |(𝔼 l, mainBill h (rowRate L (sz) ((C).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) -
        (𝔼 l, (V₁ i).split.gain W x D₁ H L h l)| ≤ 2*((r₂:ℕ)+2:ℝ)*(6*ξ) := by
  intro y B₀ hm hy hrise
  let allow := fun (_ : σ) (L : Factor E r₂) => IsUnit L ∧
    (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l:E)‖ ≤ exp (a^2))
  let g := fun (_ : σ) L l => rowRate L (sz) ((C).offset p (k l))
  let jets := fun (_ : σ) L (_ : Λ) => physicalJet A.m q₀ N₀ e L
  let I := fun i L l h => (V₁ i).split.gain W x D₁ H L h l
  have ub : ∀ Δ, Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0 Δ →
      (𝔼 l, Δ l) ≤ ξ/2 := by
    intro Δ hx'
    exact (sel 0 Δ hx').trans (by rw [add_zero]; exact small)
  refine reflected_selection allow g jets I hH hξ ?_ ?_ ?_
  · intro i L _ l
    let F := (V₁ i).split
    have hw : 0 < F.ω := (R i).pos
    have hc : 0 < F.scale := by
      unfold Split.scale
      have hb := NeZero.pos b
      positivity
    exact RowProgram.x_concave (F.program x D₁ L 0 (evenDepth r₂ H)) (F.S l) W _ _
      hc (F.leftPay W x D₁ l) H
  · intro i L hl h hh
    let F := fun i => (V₁ i).split
    have hleg : Legal B H L h :=
      ⟨hl.1,fun j τ l => (hl.2 τ j l).trans hlarge,hh⟩
    have hforward := Split.forward_marked A e D₀ J₀ r hr p i (F i) (Split.neighbors F s)
      W k x D₁ L 0 h hx (Split.neighbors_at F s x i) hleg m.hB hH (NeZero.pos b) (R i).pos
    have v := ub _ (local_extension W (Trial.congruent V₁ s) hforward)
    simp only [sub_div,expect_sub_distrib] at v
    have v' : (𝔼 l, I i L l h) - (𝔼 l, mainBill h (g i L l) (jets i L l)) ≤ ξ / 2 := by
      unfold I Split.gain
      rw [expect_sub_distrib]
      exact v
    linarith only [v',hξ]
  · intro L hl
    have hd := Trial.paired A e D₀ J₀ r hr p s P W k x D₁ m R V₁ cuts equal tests htop L hδ ha
      hx hD hH hB (fun i => (hl i).1) (fun i => (hl i).2) hD₀ hbase ρ hq hor noise ξ he ht hm hy hrise
    exact ⟨hd.some.reflect ub⟩
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Trial.candidate
