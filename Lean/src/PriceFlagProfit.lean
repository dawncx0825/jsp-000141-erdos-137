import PriceFlagMain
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

set_option maxHeartbeats 1500000 in
include hm hg hu hω hχ in
theorem flag_profit (ha : Function.Injective a)
    (h : Low v V U r X t d (flagConj hF) z Y a o (C + clearCost v r (plan v U r X t d)
      (fun l => rowDen (flagConj hF l) z)) L)
    (q : ℝ) (hprice : DeckCharge (realSlot v) (flagSym hF v P z f χ n) 0 d
      (q + principalFee d (markFee v P (flagConj hF) z n) + (depthSum d:ℝ)*((n:ℝ)/2*ω)))
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) = ∑ i, (plan v U r X t d j i:ℝ)) :
    ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ) (w : ℝ), 0 ≤ w ∧ ∀ {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E))
      (x : P.R) (u₀ : Fin (n+1) → ℝ) (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ R → R ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      (∀ i, τ (.inl i) = τ (.inl 0)) → P.isTeich x → x ≠ 0 →
      w + P.w (0,emb v 1) x ≤ D.lo * τ (.inl 0) →
      (∀ i, P.w (0,emb v 1) x + i.val*ω ≤ D.lo * u₀ i) →
      (∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ τ (.inl 0)) →
      tapRows I (v.resPrime.val^b.n) univ (flagGrid E γ m k n f) u₀ ≤ A →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      D.hi ≤ v.resPrime.val * D.lo →
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * R) →
      (∀ i, chargeAt hζ X (U i) v r t ≤ D.lo * τ (.inr i)) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧

        D.width*(q + excess hζ V U X v r t - C +
          (depthSum d:ℝ)*(P.w (0,emb v 1) x + n/2*ω)) ≤ Q.cap := by
  obtain ⟨N,lag,h₀⟩ := net_probe hζ hm hg hu v V U r X t d (flagConj hF) z Y a o _ ha h hmass
  obtain ⟨w,j,hw,hw'⟩ := flag_main (γ:=γ) hF v P hω hχ z f d q U X t hprice
  refine ⟨max N j,lag,w,hw,?_⟩
  intro b T I D R H τ ν δ A x u₀ s e l hs hr hn hR hH hb hτ hl ht htx hx hc₀ hfx hfu hft hA hi ho hD hj hk hc hc' hg' he he' hd
  obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h₀ T I D R H τ ν δ A s e l hs hr
    (by have := le_max_left N j;omega) hR hH hb hτ hl hA hi ho hD hj hk hc hc' hg' he he' hd
  have h₄ := hw' T I τ A x u₀ hr (by have := le_max_right N j;omega) (hτ _).1
    ((mul_le_mul_of_nonneg_left (((hτ _).2.1.trans (hτ _).2.2).trans hH) D.hi_pos.le).trans hb)
    ht htx hx hc₀ hfx hfu hft
  refine ⟨Q,hQ,h₁,h₂,?_⟩
  linarith only [h₃,h₄]
end
end Erdos137.Price
#print axioms Erdos137.Price.flag_profit
