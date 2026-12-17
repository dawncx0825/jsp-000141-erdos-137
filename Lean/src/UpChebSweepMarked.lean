import UpChebSweepCore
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

set_option maxHeartbeats 1800000
variable {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
  [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H δ a : ℝ}
  {A₁ : Env Y₁} {A₂ : Env Y₂}
open Real

variable [Fintype σ] [Nonempty σ]


local notation "T₀" => J₀.U.filter (fun k => k.1 = p)
local notation "ask₀" => fun _ : Fin G × σ => meshOrder A.m q₀ e
local notation "u₁" => ((Fintype.card σ:ℝ)⁻¹ * (H/2))

omit [Profiles] in
theorem marked_jet (x : State E σ G r₄) (L : σ → Factor E r₂) (i : σ) :
    jetRate (Half.ledger p (fun j : Fin r₂ => Fin.natAdd r₂ j) (C) x.history)
      (C).N T₀ Prod.snd ask₀ L i = physicalJet A.m q₀ N₀ e (L i) := by
  have hu : Set.InjOn Prod.snd (T₀ : Set (Fin G × σ)) := by
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  funext j
  rw [jetRate_one _ T₀ Prod.snd ask₀ L i (p,i) (mem_filter.mpr ⟨J₀.full p i,rfl⟩) rfl hu j]
  change (∑ a : slots₀, pivotSum (L i) (selectors E (meshOrder A.m q₀ e a)) N₀ j *
    ((A.m.band a.2).scale (J₀.band (p,i)).lo (J₀.band (p,i)).pos).len) = _
  simp only [Band.len_scale]
  exact mesh_pivots A.m q₀ N₀ e (L i) j

omit [Profiles] [Fintype σ] [Nonempty σ] in
theorem marked_blank (j : Fin r₂) (τ : E →+* ℂ) :
    (C).weight τ p (Fin.natAdd r₂ j) = 0 := by
  change discount rk D₀ (finSumFinEquiv (Sum.inr j)) = _
  simp [discount,D5.transport]

/-- Use the true blank sweep. Only the three one-dimensional slopes remain. -/
theorem Split.swept [NeZero r₂] {u₀ : Fin r₄}
    (F : σ → Split E Λ A₁ A₂ b p u₀) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    (L : σ → Factor E r₂) (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x) (hf : ∀ i, P (x.basal p i).history = (F i).packets)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : exp (3*a^3) ≤ B) (hb : 0 < b) (hw : ∀ i, 0 < (F i).ω)
    (hL : ∀ i, IsUnit (L i)) (hbound : ∀ i (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L i j l:E)‖ ≤ exp (a^2))
    (hD₀ : |D₀| ≤ a^2) (hbase : ∀ j, |(b₀) j| ≤ a^2)
    (v : FinPlace E) (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3)))
    (hc : ∀ i, (F i).Shared (F s)) (hmass : ∀ u, ((F s).c u).J.mass = (F s).ω)
    (hv : (2*B)^(3^r₄*Module.finrank ℚ E) < v.resPrime.val)
    (hdisc : v.abv (discr E) = 1) (hshort : J₀.cover.hi ≤ v.resPrime.val * J₀.cover.lo)
    (hN : 1 ≤ N₀)
    (hblank : ∀ j, ((F s).T j).Pure) (hleft : ∀ i j, ((F i).S j).Pure)
    (hor : ∀ j, Half.Orbit v ρ (k j)) (hk : ∀ j, (k j).Coprime v.resPrime.val)
    (hk₀ : ∀ j, 0 < k j)
    (T : Half.Digits p u₀ x F s (C))
    (hh : ∀ j, Half.Wide p x (C) v ρ (k j))
    (hp : ∀ j, Half.PriorReads p u₀ x D₁ H F s (C) v (k j) j)
    (ha' : ∀ j, Half.ActiveReads p u₀ x D₁ H F s (C) v T₀ Prod.snd ask₀ j)
    (ξ : ℝ) (he : u₁ * (r₂:ℕ) * overhead E ≤ ξ)
    (ht : (r₂:ℕ)*(H*(Module.finrank ℚ E*δ)) ≤ ξ/2) :
    let g := fun i l => rowRate (L i) (sz) ((C).offset p (k l))
    let jets := fun i (_ : Λ) => physicalJet A.m q₀ N₀ e (L i)
    let y := (F s).rightPay W x D₁
    let B₀ := fun l => ((r₂:ℕ):ℝ)*(C).offset p (k l)
    (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
      (H/2)*(B₀ l - rk*(Module.finrank ℚ E:ℝ)*D₀)| ≤ ξ/2) →
    (∀ l, |y (H/2+u₁) l - y 0 l - (H/2+u₁)*B₀ l| ≤ ξ/2) →
    (∀ l, |y H l - y 0 l - H*B₀ l| ≤ ξ) →
    Nonempty (PairData g jets (fun i => (F i).gain W x D₁ H (L i) (innerPoint r₂ H))
      (Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0) H ξ) := by
  intro g jets y B₀ hm hy hrise
  refine Split.pair_marked A e D₀ J₀ r hr p s F P W k x D₁ L hδ ha hx hf hD hH hB hb hw hL
    hbound hD₀ hbase (fun i j => (ρ (i,j)).resPrime.val) (fun i j => hq _) hc
    B₀ u₁ _ ξ he ht ?_ ?_ hy hrise
  · intro R lower diag det small j
    have ha₀ := ha.1
    have hB₀ : 1 ≤ B := (one_le_exp (by positivity)).trans hB
    have h := Half.core p u₀ x D₁ H F s (C) v ρ T₀ Prod.snd ask₀ (k j) j L R W
      hx hD hH hB₀ hv hdisc hshort hN (filter_subset ..) (fun a ha => (mem_filter.mp ha).2)
      (fun a _ b' _ => marked_order_le A e b') hb (hw s) hmass hc (hblank j)
      (fun i => hleft i j) hL lower det diag (fun i τ j l => (small i τ j l).trans hB)
      (hor j) (hk j) (hk₀ j) T (hh j) (hp j) (ha' j)
    simp only [marked_jet,marked_blank,sum_const_zero,expect_const univ_nonempty,add_zero] at h
    exact h
  · intro i j
    rw [rate_total A e (L i) (hL i)]
    exact hm i j

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.swept
