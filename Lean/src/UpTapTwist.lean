import PriceJet
import OAI.NumberTheory.Beal.JetBounds.Frobenius
/- Arbitrary-order version of OpenAI math d8a83e95,
   JetBounds/Frobenius (Apache-2.0). Precision covers twice the order. -/
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField Profile ProbeCalculus.BProbe
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Jets.Frame L.series P b} {x : W.Val (fun _ => 𝓞 K)}
variable {c : Cut} {f : ℝ → ℝ}

theorem frame_order (j : ℕ) (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ 2*j ≤ b.n ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, hn⟩ := available av L hk (u*M) 1 (2*j)
  refine ⟨b, T, Strip.clip b _ w, hr, hs, hn, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he


variable [IsGalois ℚ K] (T)
theorem shift_order (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : 2*j ≤ b.n) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Jets.Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Jets.Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [Price.jet_ker T I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le I s 1 g, ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, Jets.Frame.jet_bot]


end
end Erdos137.Taps
#print axioms Erdos137.Taps.frame_order
#print axioms Erdos137.Taps.shift_order
