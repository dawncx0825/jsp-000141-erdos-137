import GeomSweepArray

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
open Filter Topology

variable (U : Joint.Common E) [IsGalois ℚ E] [IsTotallyComplex E]

set_option maxHeartbeats 1400000 in
theorem actual_supply {r : E} (hr : r^2 = 3) (n : ℕ) :
    (Calibrated.ledger G P hk g n).Supply (G.mux P) U g κ (tail G P) := by
  refine ⟨routing G P g n,fun ε he => ?_⟩
  let e := (ε/12) / ((Fintype.card (Mark G) : ℝ)+1)
  let δ := ε/(8*κ)
  let η := δ / ((Fintype.card (Mark G) : ℝ)+1)
  have he' : 0 < e := by unfold e; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hb : (∑ _m : Mark G, e) ≤ ε/12 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,e]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hδ : (∑ _m : Mark G, η/2) + δ/2 ≤ δ := by
    have h : (∑ _m : Mark G, η) ≤ δ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,η]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    rw [← sum_div]
    linarith
  choose L hL using fun v m => actual_circuit G P g m hk v ℚ hr n hη
  have hR : ∀ᶠ M in atTop, ∀ v m, (L v m).Certified hk v M η :=
    eventually_all.mpr fun v => eventually_all.mpr (hL v)
  refine .of_forall fun C => ?_
  have hg : ∀ᶠ M in atTop, ∀ v, Good G P g hk C v n M δ :=
    eventually_all.mpr fun v => late_good G P g hk C v n hd
  have hs : ∀ᶠ M in atTop, ∀ v, ScalarReady G P g hk v n C M δ :=
    eventually_all.mpr fun v => scalar_ready G P g hk v n C hr hd
  obtain ⟨M,hM,hc,hg',hs'⟩ := ((eventually_gt_atTop 0).and (hR.and (hg.and hs))).exists
  filter_upwards [head_tuning G P g hk U C n hM he',self_mem_nhdsWithin] with u ht hu
  have hp : ∀ᶠ T in atTop, ∀ v, Prepared G P g hk C v n T u M :=
    eventually_all.mpr fun v => prepared G P g hk C v n u hM.le
  refine (ht.and hp).frequently.mono ?_
  rintro T ⟨⟨d,hd'⟩,hp'⟩
  let f := fun b v => Classical.choice
    (finish_ready G P g hk v U d hd' L (hp' v) (hs' v) (hc v) hδ b)
  let S := makeArray d hM hu hg' hp' (Rack.fullSet L d) f
  have hl : ExtendedDevices G P g hk U d S :=
    full_lifts d hM hu hg' hp' (Rack.fullSet L d) f
  exact ⟨S.series.batch,charges G P g U _ S.series.shifted _ hb (extended_packets G P g hk U hl),
    S.series.norms U (by unfold δ; field_simp; linarith)⟩

theorem actual_realization {r : E} (hr : r^2 = 3) : Calibrated.Realization U κ hk := by
  intro X _ _ A G D _ _ P
  let := Fintype.ofFinite X
  exact ⟨tail G P,.of_forall fun n g => actual_supply G P g hk U hr n⟩

theorem relative_realization {F : Type} [Field F] [NumberField F] [Algebra F E]
    {r : 𝓞 F} (hr : r^2 = 3) : Calibrated.Realization U κ hk := by
  apply actual_realization hk U (r := algebraMap F E (r : F))
  have h : (r : F)^2 = 3 := by
    change (algebraMap (𝓞 F) F r)^2 = 3
    rw [← map_pow,hr,map_ofNat]
  rw [← map_pow,h,map_ofNat]

theorem actual_target {r : E} (hr : r^2 = 3)
    (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Joint.Target U.P Erdos137.Up.loose G Y hk :=
  Calibrated.price G hk U (actual_realization hk U hr) hp ha


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.actual_supply
#print axioms Erdos137.Relative.Multiplex.Gather.actual_realization
#print axioms Erdos137.Relative.Multiplex.Gather.relative_realization
#print axioms Erdos137.Relative.Multiplex.Gather.actual_target
