import ScalarAccount
import ScalarBandEnvelope

namespace Erdos137.Scalar.Sink
open Module Submodule Setting Erdos137.Relative Finset
noncomputable section
variable {K S C J X : Type} [Field K] {P : Chart S C J X} {N Z : ℕ}

theorem Supply.ranked_metric [NumberField K] [NumberField.IsTotallyComplex K]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {L : S × ℕ → Submodule K (Space K N)}
    (h : Supply P N Z L) (E : NumberField.InfinitePlace K → (Fin (2*N+1) → ℂ) ≃ₗ[ℂ] U) :
    ∃ (R : Fin (2*N+1) → Request S C X)
      (Y : ℕ → Matrix (Fin (2*N+1)) (Fin (2*N+1)) K),
      (∀ i, (R i).Z = Z ∧ (R i).D = P.D ∧ ∀ s z, P.touch s z → (R i).sink.Match s z) ∧
      ∀ s, let q := fun i => (R i).sink.inlet (.inl s)
           ranks L s = q ∧ (∀ k, Adapted (fun m => L (s,m)) q (Y k)) ∧
           ∀ v m, Filter.Tendsto (fun k => logVol (fun i : {i // m ≤ q i} =>
             evaluate v (E v) (Y k i.val))) Filter.atTop (nhds 0) := by
  obtain ⟨A,ha,R,hr,hq⟩ := h
  obtain ⟨Y,hy,hl⟩ := metric_rows A ha E
  refine ⟨R,Y,hr,?_⟩
  intro s q
  have he : (fun m => L (s,m)) = rowLevel A q := funext (hq s).2
  refine ⟨ranks_eq L s A ha q (hq s).1 (hq s).2,?_⟩
  rw [he]
  exact ⟨fun k => hy k q (hq s).1,fun v m => hl v q m⟩

/-- Stability and heights only test the selected part. The
weight on each selected automorphism is exactly 79/50, even if the
marked lines on the other base embedding are arbitrary. -/
theorem selected_weights {G : Type} [Fintype G] {Y : ℕ} (hY : 9 ≤ Y) (f : G → Bool → ℝ) :
    (∑ s : BandSlot G Y, bandMass s * (bandOrder s * f s.1 s.2.1)) =
      ∑ g, (79/50) * f g true := by
  have he (s : BandSlot G Y) :
      bandOrder s * f s.1 s.2.1 = bandOrder s * f s.1 true := by
    cases hs : s.2.1 <;> simp [bandOrder,hs]
  simp_rw [he]
  rw [band_order hY (fun g a => a * f g true) (by simp)]
  exact sum_congr rfl fun _ _ => by ring

open scoped Classical in
theorem selected_incidence {G : Type} [Fintype G] {Y : ℕ} (hY : 9 ≤ Y)
    (test : G → Bool → Prop) :
    (∑ s : BandSlot G Y, bandMass s * (bandOrder s * if test s.1 s.2.1 then 1 else 0)) =
      (79/50:ℝ) * (univ.filter (fun g => test g true)).card := by
  rw [selected_weights hY (fun g b => if test g b then 1 else 0)]
  simp [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

open scoped Classical in
theorem selected_stability {G : Type} [Fintype G] {Y : ℕ} (hY : 9 ≤ Y)
    (test : G → Bool → Prop) {m a e : ℝ} (hf : a < m/2) (he : 0 < e)
    (ht : 2 * (univ.filter (fun g => test g true)).card ≤ Fintype.card G) :
    a + (∑ s : BandSlot G Y, bandMass s * (bandOrder s * if test s.1 s.2.1 then 1 else 0))/e <
      (m + (∑ s : BandSlot G Y, bandMass s * bandOrder s)/e)/2 := by
  have hh : (∑ s : BandSlot G Y, bandMass s * bandOrder s) = (79/50:ℝ)*Fintype.card G := by
    simpa [mul_comm] using selected_incidence (G:=G) hY (fun _ _ => True)
  rw [selected_incidence hY test,hh]
  have ht' : 2*((univ.filter fun g => test g true).card:ℝ) ≤ Fintype.card G := by exact_mod_cast ht
  have hc := div_le_div_of_nonneg_right ht' he.le
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hf,hc]

end
end Erdos137.Scalar.Sink
