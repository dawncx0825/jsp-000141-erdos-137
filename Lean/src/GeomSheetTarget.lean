import GeomBoundary
import GeomCopyPrice
import GeomPacketLayout

/- A sufficient supply statement with no remaining spectral or
   variance estimate. Each copy uses the two local scaled triangular
   factors and its own finite noises. A fixed per-column terminal
   charge is allowed at the last occupied slot of each path. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter NumberField
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Finite X] [Nonempty X]
  [Fintype D] [DecidableEq D] {A : Env X} (U : Common E) (P : Mux E A Unit D 1)
  {κ : ℝ} {hk : 0 < κ} {Y : Joint.Rows E A}

def sheets (G : Plan E A) (Y : Joint.Rows E A) (hk : 0 < κ)
    (c : D → ℝ) (g : Factor) (n : ℕ) :=
  (∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
    (κ * G.rest.fee + κ * (Y.test hk).fee + Y.archDebt)) +
  (𝔼 σ : E →+* ℂ, ∑ s : Mux.WindowProtocol D n,
    κ * G.sheet hk (P.factor g s) (InfinitePlace.mk σ)) +
  ∑ p : Clock.Path D n, Clock.tip P g n p * c p.1

omit [IsTotallyComplex E] [Nonempty X] in
theorem sheets_le (G : Plan E A) (Y : Joint.Rows E A) (hk : 0 < κ)
    (c : D → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ g : Factor,
       sheets P G Y hk c g n ≤ Clock.mass P g n *
        (G.nominal hk + κ * (Y.test hk).fee + δ + Y.archDebt) := by
  filter_upwards [Clock.small P c hδ] with n hn g
  have h := G.sheet_sum hk (fun s : Mux.WindowProtocol D n => P.factor g s)
  rw [← sum_mul] at h
  unfold sheets
  rw [← sum_mul]
  have he := hn g
  unfold Clock.mass at he ⊢
  linarith only [h,he]

def Trial (G : Plan E A) (Y : Joint.Rows E A) (hk : 0 < κ)
    (V : Finset (FinPlace E)) (c : D → ℝ) (n : ℕ) (g : Factor) : Prop :=
  ∃ R : Routing (P.grid g n), ∀ ε : ℝ, 0 < ε →
    ∃ ρ : InfinitePlace E → Routing.Radii (P.grid g n),
      ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧ ∃ Q : R.Batch κ T C u ρ,
      Q.Charges U ε ∧ Q.Height U V (sheets P G Y hk c g n) ε

theorem sheet_target (G : Plan E A)
    (hp : G.rest.Pure) (ha : ∀ j, (G.group j).Admissible)
    (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∃ c : D → ℝ, ∀ᶠ n in atTop, ∀ g : Factor, Trial U P G Y hk V c n g) :
    Target U.P Erdos137.Up.loose G Y hk := by
  apply nominal_target U P _ hp ha hm
  intro V hV δ hδ
  obtain ⟨c,hc⟩ := h V hV
  obtain ⟨n,hn,ht⟩ := (hc.and (sheets_le P G Y hk c hδ)).exists
  refine ⟨n,fun g => ?_⟩
  obtain ⟨R,hR⟩ := hn g
  refine ⟨R,fun ε he => ?_⟩
  obtain ⟨ρ,hρ⟩ := hR ε he
  refine ⟨ρ,hρ.mono ?_⟩
  rintro T ⟨C,u,hu,Q,hp',hq⟩
  refine ⟨C,u,hu,Q,hp',hq.mono ?_⟩
  rintro k ⟨hk',hv⟩
  exact ⟨hk',hv.trans (add_le_add (ht g) le_rfl)⟩

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.sheets_le
#print axioms Erdos137.Relative.Multiplex.sheet_target
