import UpChebTrialActive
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
theorem Trial.paired [NeZero r₂] [NeZero b]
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
    (L : σ → Factor E r₂) (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : exp (3*a^3) ≤ B)
    (hL : ∀ i, IsUnit (L i)) (hbound : ∀ i (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L i j l:E)‖ ≤ exp (a^2))
    (hD₀ : |D₀| ≤ a^2) (hbase : ∀ j, |(b₀) j| ≤ a^2)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3)))
    (hor : ∀ j, Half.Orbit m.v ρ (k j))
    (noise : Half.noise m.v ρ N₀ ≤ m.noise)
    (ξ : ℝ) (he : u₁ * (r₂:ℕ) * overhead E ≤ ξ)
    (ht : (r₂:ℕ)*(H*(Module.finrank ℚ E*δ)) ≤ ξ/2) :
    let g := fun i l => rowRate (L i) (sz) ((C).offset p (k l))
    let jets := fun i (_ : Λ) => physicalJet A.m q₀ N₀ e (L i)
    let y := (V₁ s).split.rightPay W x D₁
    let B₀ := fun l => ((r₂:ℕ):ℝ)*(C).offset p (k l)
    (∀ i l, |(V₁ i).split.leftMid W x D₁ H l - (V₁ i).split.leftPay W x D₁ l -
      (H/2)*(B₀ l - rk*(Module.finrank ℚ E:ℝ)*D₀)| ≤ ξ/2) →
    (∀ l, |y (H/2+u₁) l - y 0 l - (H/2+u₁)*B₀ l| ≤ ξ/2) →
    (∀ l, |y H l - y 0 l - H*B₀ l| ≤ ξ) →
    Nonempty (PairData g jets (fun i => (V₁ i).split.gain W x D₁ H (L i) (innerPoint r₂ H))
      (Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0) H ξ) := by
  intro g jets y B₀ hm hy hrise
  have hs : ∀ τ (i : Fin r₂), (C).scale (x.basal p s).history τ p (Fin.natAdd r₂ i) = 1 := by
    intro τ i
    change (C).scale (Function.update x.history p (some s)) τ p
      (finSumFinEquiv (Sum.inr i)) = _
    rw [marked_scale]
    simp [doubled]
  have ask : ∀ u ∈ T₀, ∀ d ∈ (C).R.slots u, ∀ i : Fin r₂,
      (C).ask u u.2 d (i.castAdd r₂) = meshOrder A.m q₀ e d i := by
    intro u _ d _ i
    change (if u.2 = u.2 then asks A e else 0) d (finSumFinEquiv (Sum.inl i)) = _
    simp [asks,transport]
  have h := Split.swept A e D₀ J₀ r hr p s (fun i => (V₁ i).split) (Split.neighbors (fun i => (V₁ i).split) s) W k x D₁ L hδ ha hx
    (Split.neighbors_at (fun i => (V₁ i).split) s x) hD hH hB (NeZero.pos b) (fun i => (R i).pos) hL
    hbound hD₀ hbase m.v ρ hq (Trial.shared V₁ s cuts equal tests) (R s).mass
    m.prime m.disc m.short m.Npos (fun j => ((V₁ s).pure j).2) (fun i j => ((V₁ i).pure j).1)
    hor m.cop m.kpos (Trial.digits V₁ s (fun τ i => marked_blank A e D₀ J₀ r hr p i τ) hs)
    (Half.wide p (C) k m x hx hH ρ noise)
    (Trial.prior V₁ s hx hD hH htop)
    (Trial.active V₁ s hx hD hH htop cuts T₀ Prod.snd ask₀ (filter_subset ..)
      (fun u hu => (mem_filter.mp hu).2) ask)
    ξ he ht hm hy hrise
  obtain ⟨data⟩ := h
  exact ⟨{data with extension := fun i => local_extension W (Trial.congruent V₁ s) (data.extension i)}⟩
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Trial.paired
