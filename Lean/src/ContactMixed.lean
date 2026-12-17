import ContactFold
import ContactVolume

namespace Erdos137.Relative
open Real MeasureTheory Set NumberField OAI.NumberTheory.Beal.Jets
open Erdos364.Relative OAI.NumberTheory.Transcendence.Arith
open scoped Interval
noncomputable section

private lemma strip_mono {p : ℝ} (hp : 2 ≤ p) (s : ℕ) {g h g' h' : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (3/25) (3/10)) (hh : IntervalIntegrable h volume (3/10) 1)
    (hg' : IntervalIntegrable g' volume (3/25) (3/10)) (hh' : IntervalIntegrable h' volume (3/10) 1)
    (hel : ∀ t, g t ≤ g' t) (heu : ∀ t, h t ≤ h' t) :
    stripIntegral p s g h ≤ stripIntegral p s g' h' := by
  have hs : 0 < p^s := pow_pos (by linarith) _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
  apply intervalIntegral.integral_mono_on (div_le_self zero_le_one (by linarith))
    ((mixedRate_int hg hh).comp_div hs.ne').intervalIntegrable
    ((mixedRate_int hg' hh').comp_div hs.ne').intervalIntegrable
  intro t _
  unfold mixedRate
  simp only [indicator]
  split_ifs <;> exact add_le_add (by first | exact hel _ | exact le_rfl)
    (by first | exact heu _ | exact le_rfl)

def foldedVolume (p : ℝ) (u b : ℕ → ℝ) (w : ℝ) :=
  ∑ s ∈ Finset.range 4, stripIntegral p s
    (fun t => firstValue (u s) (w/t)) (fun t => secondValue (u s) (b s) (w/t))

/-- Both bands at once. Values and first derivatives may vary with the shift. -/
theorem foldedVolume_ge {p c d : ℝ} {u b : ℕ → ℝ} (hp : 2 ≤ p)
    (hu : ∀ s, u s ≤ exp (-c)) (hb : ∀ s, b s ≤ exp (-d)) (w : ℝ) :
    pivotVolume c d w ≤ foldedVolume p u b w := by
  have cont {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (v : ℝ) :
      ContinuousOn (fun t => v/t) [[a,z]] :=
    continuousOn_const.div continuousOn_id
      (fun _ ht => ne_of_mem_of_not_mem ht (notMem_uIcc_of_lt ha hz))
  have hg : IntervalIntegrable (Mixed.orderOne c w) volume (3/25) (3/10) :=
    ((cont (by norm_num) (by norm_num) (w/2)).inf
      (continuousOn_const.sub (cont (by norm_num) (by norm_num) (w/2)))).intervalIntegrable
  have hh : IntervalIntegrable (Mixed.orderTwo c d w) volume (3/10) 1 :=
    ((cont (by norm_num) (by norm_num) w).inf
      (continuousOn_const.inf (continuousOn_const.sub
        (cont (by norm_num) (by norm_num) w)))).intervalIntegrable
  unfold pivotVolume foldedVolume
  rw [← stripIntegral_sum hp hg hh]
  apply Finset.sum_le_sum
  intro s _
  apply strip_mono hp s hg hh
  · exact ((firstValue_cont _).comp_continuousOn
      (cont (by norm_num) (by norm_num) w)).intervalIntegrable
  · exact ((secondValue_cont _ _).comp_continuousOn
      (cont (by norm_num) (by norm_num) w)).intervalIntegrable
  · intro t
    have he := first_bound (hu s) (w/t)
    rw [show w/t/2 = w/2/t by ring] at he
    exact he
  · intro t
    exact second_bound (hu s) (hb s) (w/t)


variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F]
  [Field E] [NumberField E] [Algebra F E]
  {P : Prism p F} {Q : Prism p E} (A : Along (algebraMap F E) P Q)
  (σ : E →+* ℂ_[p]) (f : Flag F) {r : 𝓞 F} {v : FinPlace E}

/-- All shifts in the same pair of prisms and at the same selected embedding. -/
theorem mixedVolume (hc : ComparableTeich P)
    (hA : ∀ m x, A.map (P.teich m x) = Q.teich m x)
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2)
    (hv : (PPlace.ofHom p σ).val = v)
    (z : Fin 2 → 𝓞 E) (hf : f.Fits r v (fun j => (z j:E))) :
    ∃ u b : ℕ → ℝ, pivotVolume f.c f.d f.w ≤ foldedVolume p.val u b f.w ∧
    ∀ (m : ℕ) (χ : ℂ_[p]) (x : ℝ), 0 ≤ x → ‖χ‖ = exp (-x) →
      ∃ (y : ℂ_[p]) (B : ShiftedJet P (m,σ.comp (algebraMap F E)) f.c f.d x),
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ B.L = -log ‖y‖ + x/2 ∧
      B.U = P.teich m y * P.teich m χ ∧ B.Realizes (u m) (b m) ∧
      Q.eta (m,σ)^2 ∣ Q.teich m y * Q.of (f.coldVal z) -
        Q.of (f.hotVal z) * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) ∧
      ∀ τ : E →+* ℂ_[p], τ.comp (algebraMap F E) = σ.comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * σ (f.slope (fun j => (z j:E))) →
        Q.eta (m,τ)^2 ∣ Q.teich m y * Q.of b -
          Q.of a * A.map (B.V + P.eta (m,σ.comp (algebraMap F E)) * B.Z) := by
  choose u b h using actualJet A σ f hA hr hF hv z hf
  refine ⟨u,b,foldedVolume_ge (by exact_mod_cast p.prop.two_le)
    (fun m => (h m).2.1) (fun m => (h m).2.2.2.1) _,?_⟩
  intro m χ x hx hχ
  obtain ⟨y,B,hy,hy1,hL,hU,hV,hZ,hq⟩ := (h m).2.2.2.2 χ x hx hχ
  exact ⟨y,B,hy,hy1,hL,hU,B.realizes hc hy hL hV hZ,hq⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.mixedVolume
