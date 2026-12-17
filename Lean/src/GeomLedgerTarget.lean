import GeomLedger

/- Quantifiers in the comparison. The cutoff C fixes the complete
   radius vector before the choice of T. The tail coefficient is
   independent of the path length and the dilation g. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice Finset Joint Real Filter NumberField
open scoped Classical BigOperators Topology
variable {D E X : Type} [Field E] [NumberField E] [Fintype D] [DecidableEq D]
  {A : Env X} (P : Mux E A Unit D 1)
  [Finite X] [Nonempty X] {κ : ℝ} (W : Joint.Common E)
  {G : Plan E A} {Y : Joint.Rows E A} {hk : 0 < κ} {n : ℕ} {g : Factor}

namespace Ledger

omit [Finite X] [Nonempty X] [NumberField E] in
theorem small_cutoff (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (κ : ℝ) :
    Tendsto (cutoff (D := D) n κ) atTop (𝓝 0) := by
  have h : Tendsto (fun C : ℝ => -2*C) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  unfold cutoff
  simpa only [Function.comp_def,zero_div,mul_zero] using
    ((tendsto_exp_atBot.comp h).div_const 2).const_mul (κ * (Fintype.card (Clock.Path D n) : ℝ))

variable (H : Ledger E D n)

def Norms (b : D → ℝ) {R : Routing (P.grid g n)} {T C u : ℝ}
    (Q : R.Batch κ T C u (H.radii P g C)) (ε : ℝ) : Prop :=
  ∃ᶠ k in W.Z.U, ∃ h : Q.n ≤ W.Z.b k,
    letI : Fintype ((P.grid g n).Assign (W.Z.b k)) := Fintype.ofFinite _
    ∀ v, κ * ((Q.d _ h).info v).B ≤ κ * H.norm P g b v + ε/4

def Supply (g : Factor) (κ : ℝ) (b : D → ℝ) : Prop :=
  ∃ R : Routing (P.grid g n), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ C : ℝ in atTop, ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∃ᶠ T in atTop, ∃ Q : R.Batch κ T C u (H.radii P g C),
        Q.Charges W ε ∧ H.Norms P W b Q ε

theorem trial (cov : H.Covered P G Y hk g) (V : Finset (FinPlace E))
    (b : D → ℝ) (h : H.Supply P W g κ b) :
    Trial W P G Y hk V (tail P κ b) n g := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,fun ε hε => ?_⟩
  obtain ⟨C,hC,hc⟩ := ((hR ε hε).and ((small_cutoff D n κ).eventually
    (gt_mem_nhds (show 0 < ε/8 by linarith)))).exists
  let a := (Newton.mass V + 1)
  have hl : Tendsto (fun u : ℝ => a*u*markerFee (P.grid g n) C) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.const_mul a).mul_const (markerFee (P.grid g n) C)
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,hw,ht⟩ := (hs.and (hC.and (hl.eventually
    (gt_mem_nhds (show 0 < ε/8 by linarith))))).exists
  refine ⟨H.radii P g C,hw.mono ?_⟩
  rintro T ⟨Q,hQ,hN⟩
  refine ⟨C,u,hu,Q,hQ,H.height P G Y hk W cov V b Q ?_ hN⟩
  unfold a at ht
  linarith only [hc,ht]

end Ledger

theorem ledger_target [IsTotallyComplex E]
    (hp : G.rest.Pure) (ha : ∀ j, (G.group j).Admissible)
    (hm : Exact P (G.test + Y.test hk))
    (h : ∃ b : D → ℝ, ∀ᶠ n in atTop, ∀ g : Factor, ∃ H : Ledger E D n,
      H.Covered P G Y hk g ∧ H.Supply P W g κ b) :
    Target W.P Erdos137.Up.loose G Y hk := by
  obtain ⟨b,hb⟩ := h
  refine sheet_target W P G hp ha hm (fun V _ => ⟨Ledger.tail P κ b,hb.mono ?_⟩)
  intro n hn g
  obtain ⟨H,hc,hs⟩ := hn g
  exact H.trial P W hc V b hs

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Ledger.trial
#print axioms Erdos137.Relative.Multiplex.ledger_target
