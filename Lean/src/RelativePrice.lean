/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/Savings.lean, Apache License 2.0.
The capacity multiplier is the number of relative embeddings. The
logarithmic correction subtracts the contribution of the quadratic base.
-/
import RelativeSavings
import RelativeProfile

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField Module Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter ProbeCalculus.BProbe

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E]
  [NumberField F] [NumberField E] [Algebra F E] [FiniteDimensional F E]
  {Q : Prism p E} {P : Prism p F} {r : 𝓞 F}

def remainder (p : Nat.Primes) (E : Type) [Field E] [NumberField E]
    (k : ℕ) (f : Spectral.Flag) (δ A U : ℝ) (D : Band) : ℝ :=
  k * (2*(U-A)*D.len - f.psi D - 2*δ*D.width) +
    (log ‖(discr E : ℂ_[p])‖ - k * log ‖(12 : ℂ_[p])‖) * D.width

theorem sum_remainder {I : Band} (L : Fold p I) (k : ℕ) (f : Spectral.Flag) (δ A U : ℝ) :
    ∑ D ∈ L.parts, ∑ m ∈ L.shifts D, remainder p E k f δ A U (tile p D m) =
      remainder p E k f δ A U I := by
  simp only [remainder,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    L.sum_len,L.sum_width,L.sum_psi]

def Priced (Q : Prism p E) (s : Finset (E →+* ℂ_[p])) (hot cold : s → 𝓞 E)
    (f : Spectral.Flag) (δ : ℝ) (b : Budget p) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L Q b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    Covers T I α G (A+f.w/2) → Covers T I β G (A-f.w/2) →
    (requests T I α β m s hot cold D U).defect G ≤
      remainder p E s.card f δ A U (tile p D m)

theorem eventually_priced [IsGalois ℚ E] (C : Along (algebraMap F E) P Q)
    (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
    (hr : r^2 = 3) (hF : finrank ℚ F = 2) (φ : F →+* ℂ_[p])
    (hot cold : fiber (algebraMap F E) φ → 𝓞 E)
    (f : Spectral.Flag) {δ A : ℝ} (hA : f.w/2 ≤ A) (D : Band) (m : ℕ)
    (c : Cleared Q m (C.factor m φ) δ f.c f.d (fiber (algebraMap F E) φ) hot cold) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p, Priced Q (fiber (algebraMap F E) φ) hot cold f δ b A U D m := by
  obtain ⟨ψ,hne,hpair⟩ := partner hF φ
  have hs := C.split m hne hpair
  have hp := C.associated_factor hF m φ
  obtain ⟨H,hdisc⟩ := discount C W hr hF m φ (fun σ _ => c.pivot_ne σ) (fun σ _ => c.pivot_w σ)
  obtain ⟨B,hB,hcont⟩ := contains hs hp (fun σ _ => c.pivot_ne σ)
  filter_upwards [Design.eventually p D m f hA c.nonneg c.shift H hB] with U h
  filter_upwards [h,ample_shifts p m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (savings T I (f:=f) c R hs hp hm ha hb (hcont hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (hdisc hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [remainder,tile,Band.len_scale,Band.width_scale,fiber_card]
  unfold tile factor at net
  unfold factor
  linear_combination (finrank F E : ℝ) * net

theorem row_priced [IsGalois ℚ E] [IsGalois F E] (C : Along (algebraMap F E) P Q)
    (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
    (hr : r^2 = 3) (hF : finrank ℚ F = 2) (σ₀ : E →+* ℂ_[p])
    (u v : 𝓞 E) (hu : σ₀ u ≠ 0) (f : Spectral.Flag)
    (hx : ‖σ₀ v / σ₀ u‖ ≤ exp (-f.c))
    (hd : ∀ J : Erdos364.Jet ℂ_[p] ℂ_[p], J.Good ((σ₀.comp (algebraMap F E)) r) →
      ‖J.D (σ₀ v / σ₀ u)‖ ≤ exp (-f.d))
    {A : ℝ} (hA : f.w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p,
      Priced Q (fiber (algebraMap F E) (σ₀.comp (algebraMap F E)))
        (lifted σ₀ u) (lifted σ₀ v) f (-log ‖σ₀ u‖) b A U D m := by
  obtain ⟨c⟩ := C.row σ₀ hr hF m u v hu f.c_nonneg hx hd
  exact eventually_priced C W hr hF _ _ _ f hA D m c

end Erdos364.Relative
