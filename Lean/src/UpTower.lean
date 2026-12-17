import UpField
import UpChoose
import UpFrameData
import UpMarkMean
import PriceDelta

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar NumberField Module Finset Real
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

def topVolume {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra F E] [IsGalois F E] [IsTotallyReal F] (X n a : ℕ) (H : Gal(E/F) → ℝ) (ε : ℝ) :=
  FrameData n (finrank F E) (pivotSum E a) (contactSum E a)
    (chargeSum E a) orderMass (markedSum H) (edgeVolume F E) ε (Trace.profile X)

/-- The short-row argument needs both stability bounds on the main block. -/
structure StableBase (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] (a : ℕ) (q : K) (i : FinitePlace K → Fin 12) : Prop where
  degree_min : 2 ≤ finrank F K
  distinct : Function.Injective (fun τ : Gal(K/F) => τ q)
  concentration : ∃ hw : WedgeBound a i, (realFrame i hw).Stable

def TowerCase : Prop :=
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
      (ζ : E), IsPrimitiveRoot ζ c.M → IntermediateField.adjoin K ({ζ} : Set E) = ⊤ →
    let u := algebraMap F E (r:F)
    let y := algebraMap K E q
    let U := ∑ v ∈ s, delta v 1 q / degree K
    ∀ H : Gal(E/F) → ℝ,
      (∀ g, (∑ v : InfinitePlace E, (v.mult:ℝ)*marksLog u y v (g,true)) =
        degree E * (H g + U)) →
      ∃ n : ℕ, 0 < n ∧ Even n ∧ Nonempty (topVolume X n a H (3*ε))

set_option maxHeartbeats 2000000 in
theorem tower_packets (h : TowerCase) : PacketInput Trace.profile := by
  intro K _ _ _ _ a ha haR haL r ζ I z hr hζ hi he hI q B _ _ _ _ hF hdeg _ _ _ i hw _ _ _ r₀ flags _ hfits
  intro X hX ε hε
  have heps : 0 < ε/3 := by positivity
  obtain ⟨c⟩ := choose_aux B X heps
  letI : NeZero c.M := ⟨c.prime.ne_zero⟩
  apply Erdos137.Up.over (base r) B c.M
  intro E _ _ _ _ _ _ _ _ _ ξ hξ hg
  have hn : 1 < a+1 := by omega
  let s := markSet (1 : Gal(B/(base r)))
  have hs : ∀ v : FinitePlace B, v ∉ s → v (generator r q) ≤ 1 :=
    mark_small hr (mark_good hn hr hζ hi he (1 : Gal(B/(base r)))).1
  have hm (g : Gal(E/(base r))) :
      (∑ v : InfinitePlace E, (v.mult:ℝ)*marksLog (algebraMap (base r) E (r₀:base r))
        (algebraMap B E (generator r q)) v (g,true)) =
        degree E * (upMark q ζ g + markAdjustment r q) := by
    rw [up_mark,mark_height hn hr hζ hi he hI]
    have h' := mark_mean (q:=q) hr hζ g
    rw [mark_height hn hr hζ hi he hI] at h'
    exact h'
  obtain ⟨n,hn',hv,⟨A⟩⟩ := h (integralRoot_sq hr) hF (a+1) (generator r q) i s
    hs hfits ⟨hdeg,marked_injective r q,hw,realFrame_stable a ha haR haL i hw⟩ X hX (ε/3) heps c ξ hξ hg (upMark q ζ) hm
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at A
  exact ⟨finrank B E,n,finrank_pos,hn',hv,packetOfEnlargement (L:=E) hr hζ i A⟩

theorem tower_height (h : TowerCase) : HeightInput :=
  Trace.height_of_packets (tower_packets h)

end
end Erdos137.Up
#print axioms Erdos137.Up.tower_packets
#print axioms Erdos137.Up.tower_height
