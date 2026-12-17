import PriceMarkRead
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : FinPlace E) (P : Prism v.resPrime E)
  {α γ : Type} [Fintype α] [Fintype γ]
  {m : α → ℕ} {k n r : ℕ} (g : Branch E r → Gal(E/F)) (z : Fin 2 → 𝓞 E)
  (d : Branch E r → Fin (n+1) → ℕ) (U : Whole m k → Actual E) (X t a : ℝ)

omit [NumberField F] in
theorem low_main_cap (h : DeckCharge (realSlot v) (prismMark v P g z n) 0 d
      (a + principalFee d (markFee v P g z n))) :
    ∃ (lag : ℝ) (q : ℕ), 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
      {b : Budget v.resPrime} (T : Jets.Frame L P b) (I : Sector) {D : Band}
      (τ : Fin (n+1) ⊕ Whole m k → ℝ) {H : ℝ},
      r ≤ b.shifts → q ≤ b.n → 0 ≤ H → D.hi*H ≤ b.energy → lag ≤ D.lo*H →
      (∀ i, τ (.inl i) = H) →
      (lowMain v T I (γ:=γ) r d g z D τ).cap ≤ returnMass r d D (τ ∘ Sum.inl) -
        D.width * (a + clearCost v r (plan v U r X t d) (fun c => rowDen (g c) z)) := by
  obtain ⟨lag,q,h₀,h⟩ := h
  refine ⟨lag,q,h₀,?_⟩
  intro ι u L b T I D τ H hr hq hH hb hl ht
  have hf := Strip.rect_flat hH hb
  have hh : (Strip.rect b D H).High D lag := by
    refine ⟨hf.onBand,fun x hx => ?_⟩
    rw [hf.of_mem hx]
    exact hl.trans (mul_le_mul_of_nonneg_right hx.1 hH)
  have hs (c : Branch E r) : (realSlot v c).1 ≤ b.shifts :=
    (Nat.le_of_lt_succ c.1.isLt).trans hr
  have hz : deck T I (realSlot v) 0 (prismMark v P g z n) (Strip.rect b D H) = ⊥ := by
    rw [deck_axis]
    refine eq_bot_iff.mpr (Finset.sup_le fun c _ => Finset.sup_le fun i _ => ?_)
    simp [T.jet_zero I (hs c)]
  have hc := h T I hs hq hh
  rw [hz,hf.area] at hc
  have hm : returnMass r d D (τ ∘ Sum.inl) = (depthSum d:ℝ)*(D.len*H) := by
    simp only [returnMass,Function.comp_apply,ht,depthSum,Nat.cast_sum,sum_mul]
  rw [lowMain_deck v T I g z d D τ ht,hm,clear_split v P g z n U X t d]
  refine (cap_pull_le ..).trans ?_
  simpa [depthSum,principalFee,sub_le_iff_le_add,sub_eq_add_neg,add_comm] using hc
end
end Erdos137.Price
#print axioms Erdos137.Price.low_main_cap
