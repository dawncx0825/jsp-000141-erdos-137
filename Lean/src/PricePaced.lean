import PricePace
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

def Paced (L : Series u) (P : Prism v.resPrime E) (ω gain : ℝ) : Prop :=
    ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ (n:ℝ)/2*f.w ≤ c ∧ ∀ {b : Budget v.resPrime}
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
theorem Rebate.paced {gain : ℝ}
    (h : Rebate hζ v V U r X t d f Y a (fun i => o (part i)) L P ω gain) :
    Paced v V U r X t d f Y a o L P ω gain := by
  obtain ⟨N,lag,w,hw,h⟩ := h
  obtain ⟨c,hc,hf,hω,hw',hl,hV,hU⟩ := pace_bound lag
    (fun i => chargeAt hζ X (V i) v r t) (fun i => chargeAt hζ X (U i) v r t)
    ((n:ℝ)/2*f.w) ((n:ℝ)/2*(ω+1)) w
  refine ⟨N,c,hc,hf,?_⟩
  intro b T I D R H top ρ ε s e l hs hr hn hH hb hp hD hε hρ hρ' hd hj hk hg he he' hl'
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
#print axioms Erdos137.Price.Rebate.paced
