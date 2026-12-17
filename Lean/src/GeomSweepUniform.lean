import GeomSweepOut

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

namespace Attempt
variable {G P g m hk v}
   {α : Type} (l : Ultrafilter α) (Y : α → Attempt G P g m hk v n)

theorem eventually_closeQ (hd : Tendsto (fun t => (Y t).d) l atTop)
    (he : Tendsto (fun t => (Y t).e) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in (l : Filter α), (Y t).closeQ δ := by
  obtain ⟨a,ha⟩ := ultra_limit l (fun t => (Y t).a)
  obtain ⟨u,hy,hx⟩ := out_limit l Y ha hd he
  let S := fixed G P g m hk v a 0
  have h1 := S.hz.eventually_Q S.hs (outZ_limit l Y ha he) hy (half_pos hδ)
  let A t := fixed G P g m hk v (Y t).a 0
  have he' : Tendsto (fun t => (A t).Z) l (𝓝 S.Z) :=
    ((fixed_cont G P g m hk v 0).tendsto a).comp ha
  have h2 := S.hz.tendsto_Q S.hs he' hx (fun t => (A t).hz)
  filter_upwards [h1,h2.eventually (lt_mem_nhds
    (sub_lt_self (Q S.Z S.hz u) (half_pos hδ)))] with t ht h
  obtain ⟨hz,hz'⟩ := ht
  have h' : Q S.Z S.hz u - δ / 2 < Q (A t).Z (A t).hz (Y t).ideal.output := h
  refine ⟨hz,hz'.trans ?_⟩
  change Q S.Z S.hz u + δ/2 ≤ Q (A t).Z (A t).hz (Y t).ideal.output + δ
  linarith only [h']

end Attempt

theorem uniform_q (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ Y : Attempt G P g m hk v n,
      Y.d = d → Y.e = e → Y.closeQ δ := by
  by_contra! h
  have hbad (t : ℕ) : ∃ Y : Attempt G P g m hk v n,
      Y.d = t ∧ Y.e = 1 / ((t:ℝ)+1) ∧ ¬ Y.closeQ δ :=
    h t _ (by positivity)
  choose Y hd he hb using hbad
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hd' : Tendsto (fun t => (Y t).d) l atTop := by
    simp only [hd]
    exact tendsto_id.mono_left hl
  have he' : Tendsto (fun t => (Y t).e) l (𝓝 0) := by
    simp only [he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  obtain ⟨t,ht⟩ := (Attempt.eventually_closeQ l Y hd' he' hδ).exists
  exact hb t ht

theorem cov_polys (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ Z : ℕ → CovData G (D := D) m n, ∀ a : disk G P g m hk v n, ∀ q i j,
      ‖projectZ G P g m hk v a Z q i j - fixedZ G P g m hk v a q i j‖ ≤ e := by
  choose Z hZ using fun q i j => fixed_series G P g m hk v (n := n) (q+1) i j e he
  exact ⟨Z,fun a q i j => (hZ q i j a).le⟩


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.uniform_q
#print axioms Erdos137.Relative.Multiplex.Gather.cov_polys
