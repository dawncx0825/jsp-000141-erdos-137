import PriceAuxDeck
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  (V U : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β) (D : Band) (τ : γ ⊕ α → ℝ)
  (d : Branch E r → γ → ℕ)

include hm hg hu in
theorem net_excess (hs : r ≤ b.shifts)
    (hj : ∀ i j, 2*marks v r X t (U i) j ≤ b.n)
    (hb : ∀ i, D.hi * τ (.inr i) ≤ b.energy) (ht : ∀ i, 0 ≤ τ (.inr i))
    (hch : ∀ i, chargeAt hζ X (U i) v r t ≤ D.lo * τ (.inr i))
    (A J : BProbe L I (fun _ => β → b.alphabet E)) (C : ℝ) :
    let O := exitRegister v T I U r X t F D (τ ∘ Sum.inr)
    returnMass r d D (τ ∘ Sum.inl) - J.defect A + D.width*(excess hζ V U X v r t - C)
      ≤ returnMass r (fun c => Sum.elim (d c) (fun i => marks v r X t (U i) c)) D τ -
        D.width*(C + ∑ i, chargeAt hζ X (V i) v r t) - (O ⊔ J).defect A := by
  intro O
  have he := exit_price hζ hm hg hu v T I U r X t F D (τ ∘ Sum.inr) hs hj hb ht hch
  have hd : (O ⊔ J).defect A ≤ O.cap + J.defect A := by
    simpa only [bot_sup_eq,defect_bot] using (defect_sup (P:=O) (Q:=⊥) (P':=J) (Q':=A))
  change O.cap ≤ _ at he
  rw [excess,sum_sub_distrib]
  simp only [returnMass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Finset.sum_add_distrib] at he ⊢
  linarith only [he, hd]
end
end Erdos137.Price
#print axioms Erdos137.Price.net_excess
