import PriceScalarBonus
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (g : Branch E r → Gal(E/F))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

set_option maxHeartbeats 1500000 in
include hm hg hu in
theorem bonus_probe (ha : Function.Injective a) (h : Low v V U r X t d g z Y a o C L)
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) = ∑ i, (plan v U r X t d j i:ℝ)) :
    ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ), ∀ {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E))
      (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ R → R ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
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
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧
        returnMass r d D (τ ∘ Sum.inl) - (lowMain v T I (γ:=γ) r d g z D τ).defect A +
          D.width*(excess hζ V U X v r t - C + D.lo * scalarMass v U r X t (fun i => δ (.inr (.inr i)))) ≤ Q.cap := by
  obtain ⟨N,lag,h⟩ := h
  refine ⟨N,lag,?_⟩
  intro b P T I D R H τ ν δ A s e l hs hr hn hR hH hb hτ hl hA hi ho hD hj hk hc hδ hc' hg' he he' hd
  have h₁ (i) : D.hi * τ i ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (((hτ i).2.1.trans (hτ i).2.2).trans hH) D.hi_pos.le).trans hb
  have h₂ := h T I D R τ ν δ A hr hn hR
    ((mul_le_mul_of_nonneg_left hH D.hi_pos.le).trans hb) hτ hl hA hi ho
  let J := lowMain v T I (γ:=γ) r d g z D τ
  let O := lowAux v T I (γ:=γ) U r X t D τ
  obtain ⟨Q,hQ,h₃,h₄,h₅⟩ := rescue hζ hm hg hu v T I V r X t
    (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) (plan v U r X t d) s hs hR hH hr hD
    (sources_onto v ha) hj hb hc hg' he he' hd A (O ⊔ J) τ C hmass h₂
  refine ⟨Q,hQ,h₃,h₄,?_⟩
  have hx (i : Whole m k) : readsAt I A (δ (.inr (.inr i))) (auxForm v (b:=b) γ n i) := by
    have he := reads_row (L:=L) I (v.resPrime.val^b.n) univ (pureMatrix Y) δ
      (mem_univ (.inr (.inr i))) le_rfl
    rw [grid_identity] at he
    exact he.trans hA
  exact (net_bonus hζ hm hg hu v T I V U r X t (auxForm v (b:=b) γ n) D τ d hr hk
    (fun i => h₁ _) (fun i => δ (.inr (.inr i))) hδ hc' A J C hx).trans h₅
end
end Erdos137.Price
#print axioms Erdos137.Price.bonus_probe
