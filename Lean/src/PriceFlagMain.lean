import PriceFlagPull
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Erdos137.Scalar.Frame Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (v : FinPlace E) (P : Prism v.resPrime E) {χ : ℂ_[v.resPrime]} {w : ℝ}
  (hw : 0 ≤ w) (hχ : ‖χ‖ = Real.exp (-w)) {r n : ℕ}
  (z : Fin 2 → 𝓞 E) (f : Flag F) (d : Branch E r → Fin (n+1) → ℕ) (a : ℝ)

variable {α γ : Type} [Fintype α] [Fintype γ]
  {m : α → ℕ} {k : ℕ} (U : Whole m k → Actual E) (X t : ℝ)
include hw hχ in
set_option maxHeartbeats 1200000 in
theorem flag_main (h : DeckCharge (realSlot v) (flagSym hF v P z f χ n) 0 d
      (a + principalFee d (markFee v P (flagConj hF) z n) + (depthSum d:ℝ)*((n:ℝ)/2*w))) :
    ∃ (lag : ℝ) (N : ℕ), 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
      {b : Budget v.resPrime} (T : Jets.Frame L P b) (I : Sector) {D : Band}
      (τ : Fin (n+1) ⊕ Whole m k → ℝ) {H : ℝ}
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E))
      (x : P.R) (u : Fin (n+1) → ℝ),
      r ≤ b.shifts → N ≤ b.n → 0 ≤ H → D.hi*H ≤ b.energy →
      (∀ i, τ (.inl i) = H) → P.isTeich x → x ≠ 0 →
      lag + P.w (0,emb v 1) x ≤ D.lo * H →
      (∀ i, P.w (0,emb v 1) x + i.val*w ≤ D.lo * u i) →
      (∀ i, 0 ≤ u i ∧ u i ≤ H) →
      tapRows I (v.resPrime.val^b.n) univ (flagGrid E γ m k n f) u ≤ A →
      (lowMain v T I (γ:=γ) r d (flagConj hF) z D τ).defect A ≤ returnMass r d D (τ ∘ Sum.inl) -
        D.width * (a + clearCost v r (plan v U r X t d) (fun c => rowDen (flagConj hF c) z) +
          (depthSum d:ℝ)*(P.w (0,emb v 1) x + n/2*w)) := by
  obtain ⟨lag,N,h₀,hc⟩ := flag_cap hF v P hw hχ z f d _ h
  refine ⟨lag,N,h₀,?_⟩
  intro ι μ L b T I D τ H A x u hr hn hH hb ht htx hx hg he hu hA
  let F₀ (i) := Strip.rect b D (u i)
  have hf (i) : (F₀ i).Flat D (u i) := Strip.rect_flat (hu i).1
    ((mul_le_mul_of_nonneg_left (hu i).2 D.hi_pos.le).trans hb)
  have hh := Strip.rect_flat hH hb
  have hg' : (Strip.rect b D H).High D (lag + P.w (0,emb v 1) x) := by
    refine ⟨hh.onBand,fun y hy => ?_⟩
    rw [hh.of_mem hy]
    exact hg.trans (mul_le_mul_of_nonneg_right hy.1 hH)
  have hf' (i) : (F₀ i).High D (P.w (0,emb v 1) x + i.val*w) := by
    refine ⟨(hf i).onBand,fun y hy => ?_⟩
    rw [(hf i).of_mem hy]
    exact (he i).trans (mul_le_mul_of_nonneg_right hy.1 (hu i).1)
  have hle (i) : F₀ i ≤ Strip.rect b D H :=
    (flat_tilt (hf i) hh (le_refl 0) (mul_nonneg D.pos.le (sub_nonneg.mpr (hu i).2))).trans
      (Strip.tilt_le _ _)
  have hq := hc T I F₀ x hr hn htx hx hg' hf' hle
  have hm : returnMass r d D (τ ∘ Sum.inl) = (depthSum d:ℝ)*(D.len*H) := by
    simp only [returnMass,Function.comp_apply,ht,depthSum,Nat.cast_sum,sum_mul]
  rw [lowMain_deck v T I (flagConj hF) z d D τ ht,hm,
    clear_split v P (flagConj hF) z n U X t d]
  rw [hh.area] at hq
  exact (defect_mono le_rfl ((flag_taps v T I f u F₀ hf).trans hA)).trans
    ((defect_pull_le ..).trans hq)
end
end Erdos137.Price
#print axioms Erdos137.Price.flag_main
