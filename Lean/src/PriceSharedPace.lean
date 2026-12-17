import PriceSharedBonus
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

def SharedRebate (P : Prism v.resPrime E) (ω gain : ℝ) : Prop :=
    ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ) (w : ℝ), 0 ≤ w ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (top ρ ε : ℝ) (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ R → R ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      (∀ i, τ (.inl i) = τ (.inl 0)) → 0 < ε →
      |ω-D.lo*f.w| ≤ ρ → (n:ℝ)/2*(ω+ρ) ≤ D.lo*top →
      w ≤ D.lo * (τ (.inl 0) - top) → top + (n:ℝ)/2*f.w ≤ τ (.inl 0) →
      (∀ i, 0 ≤ δ (.inr (.inl i)) ∧ δ (.inr (.inl i)) ≤ top - (n:ℝ)/2*f.w) →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      D.hi ≤ v.resPrime.val * D.lo →
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * R) →
      (∀ i, 0 ≤ δ (.inr (.inr i)) ∧ δ (.inr (.inr i)) ≤ τ (.inr i)) →
      (∀ i, chargeAt hζ X (U i) v r t ≤ D.lo * (τ (.inr i) - δ (.inr (.inr i)))) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          tapRows I (v.resPrime.val^b.n) univ (hotRows f Y) (hotDepth δ (weightedTop f n top)) ∧

        D.width*(gain + D.lo * scalarMass v U r X t (fun i => δ (.inr (.inr i))) +
          (depthSum d:ℝ)*(D.lo*top - (n/2*ρ + ε))) ≤ Q.cap

variable {hζ v V U r X t d f Y a o}

set_option maxHeartbeats 950000 in
theorem SharedBonus.shared_rebate {gain : ℝ} (h : SharedBonus hζ v V U r X t d f Y a o P ω gain) (hw : 0 ≤ ω) :
    SharedRebate hζ v V U r X t d f Y a o P ω gain := by
  obtain ⟨N,lag,w,hw',h⟩ := h
  refine ⟨N,lag,w,hw',?_⟩
  intro ι u L b T I D R H τ ν δ top ρ ε s e l hs hr hn hR hH hb hτ hl ht hε hρ ha hw₀ hu hd hi ho hD
    hj hk hc hδ hc' hg he he' hl'
  obtain ⟨x,hx,hxn,hx',hx₁,hx₂⟩ := band_weight v P f n top ω ρ ε D hw hε hρ ha
  have htop (i) : 0 ≤ weightedTop f n top i ∧ weightedTop f n top i ≤ τ (.inl 0) :=
    ⟨((hd i).1.trans (hd i).2).trans (top_le f n top i).1,(top_le f n top i).2.trans hu⟩
  obtain ⟨htap,hgrid⟩ := hot_reads I f Y δ (weightedTop f n top) b
    (fun i => ⟨(hd i).1,fun j => (hd i).2.trans (top_le f n top j).1⟩)
  obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h T I D R H τ ν δ _ x _ s e l hs hr hn hR hH hb hτ hl ht hx hxn
    (by linarith only [hw₀,hx']) hx₁ htop htap hgrid hi ho hD hj hk hc hδ hc' hg he he' hl'
  refine ⟨Q,hQ,h₁,h₂,le_trans ?_ h₃⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx₂ (Nat.cast_nonneg _))) D.width_pos.le
end
end Erdos137.Price
#print axioms Erdos137.Price.SharedBonus.shared_rebate

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (C : ℝ)

def SharedPaced (P : Prism v.resPrime E) (ω gain : ℝ) : Prop :=
    ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ (n:ℝ)/2*f.w ≤ c ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (top : Option (Whole m k) → ℝ) (ρ ε : ℝ) (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → R ≤ H → D.hi * H ≤ b.energy →
      Pace o top R c → 1 ≤ D.lo → 0 < ε → |ω-D.lo*f.w| ≤ ρ → ρ ≤ 1 →
      D.hi ≤ v.resPrime.val * D.lo →
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          tapRows I (v.resPrime.val^b.n) univ (hotRows f Y) (panelDepth top R n f γ) ∧

        D.width*(gain + D.lo * scalarMass v U r X t (fun i => top (some i)) +
          (depthSum d:ℝ)*(D.lo*top none - (n/2*ρ + ε))) ≤ Q.cap

variable {hζ v V U r X t d f Y a o}

set_option maxHeartbeats 1100000 in
theorem SharedRebate.shared_paced {gain : ℝ}
    (h : SharedRebate hζ v V U r X t d f Y a (fun i => o (part i)) P ω gain) :
    SharedPaced v V U r X t d f Y a o P ω gain := by
  obtain ⟨N,lag,w,hw,h⟩ := h
  obtain ⟨c,hc,hf,hω,hw',hl,hV,hU⟩ := pace_bound lag
    (fun i => chargeAt hζ X (V i) v r t) (fun i => chargeAt hζ X (U i) v r t)
    ((n:ℝ)/2*f.w) ((n:ℝ)/2*(ω+1)) w
  refine ⟨N,c,hc,hf,?_⟩
  intro ι u L b T I D R H top ρ ε s e l hs hr hn hH hb hp hD hε hρ hρ' hd hj hk hg he he' hl'
  let τ (i : Fin (n+1) ⊕ Whole m k) := top (part i) + c
  let ν (i : Fin (n+1) ⊕ Whole m k) := top (part i) + 2*c
  have h₀ : c ≤ top none := by linarith only [hc,hp.lo none]
  have h₁ : c ≤ R := by linarith only [hc,h₀,hp.hi none]
  have h₂ := le_mul_of_one_le_left hc hD
  have hτ (i) : 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R := by
    unfold τ ν
    constructor
    · linarith only [hc,hp.lo (part i)]
    constructor <;> linarith only [hc,hp.hi (part i)]
  refine h T I D R H τ ν (floorDepth top R n f γ) (top none) ρ ε s e l hs hr hn
    (hc.trans h₁) hH hb hτ ?_ (fun _ => rfl) hε hρ ?_ ?_ ?_ ?_
    (fun j _ => (hτ j).2.2) (fun j i hij => hp.earlier hf i j hij) hd hj hk
    ?_ ?_ ?_ hg he he' hl'
  · intro i;unfold τ ν
    rw [show top (part i) + 2*c - (top (part i)+c) = c by ring]
    exact (hl i).trans h₂
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρ') (by positivity)).trans
      (hω.trans (h₀.trans (le_mul_of_one_le_left (hc.trans h₀) hD)))
  · change w ≤ D.lo * (top none + c - top none)
    rw [add_sub_cancel_left];exact hw'.trans h₂
  · exact add_le_add le_rfl hf
  · exact fun _ => ⟨sub_nonneg.mpr (hf.trans h₀),le_rfl⟩
  · exact fun i => (hV i).trans (h₁.trans (le_mul_of_one_le_left (hc.trans h₁) hD))
  · intro i
    change 0 ≤ top (some i) ∧ top (some i) ≤ top (some i) + c
    constructor <;> linarith only [hc,hp.lo (some i)]
  · intro i
    change _ ≤ D.lo * (top (some i) + c - top (some i))
    rw [add_sub_cancel_left]
    exact (hU i).trans h₂
end
end Erdos137.Price
#print axioms Erdos137.Price.SharedRebate.shared_paced
