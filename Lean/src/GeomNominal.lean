import GeomLetterPrice
import GeomOrdinary

/- The grouping and routing can now use the actual nominal matrix
   prices at the places of E. They need no spectral kernel or spacing
   estimate as additional input. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter NumberField
open scoped Classical BigOperators

namespace Joint.Plan
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {A : Env X} (G : Plan E A) {κ : ℝ}

def atPlace (hk : 0 < κ) (v : InfinitePlace E) :=
  ∑ j, (G.group j).ω * ∑ i, (G.group j).nodePrice hk i v.embedding

def nominal (hk : 0 < κ) :=
  κ * G.rest.fee + (𝔼 σ : E →+* ℂ, G.atPlace hk (InfinitePlace.mk σ))

omit [Nonempty X] in
theorem nominal_le (hk : 0 < κ) (ha : ∀ j, (G.group j).Admissible) :
    G.nominal hk ≤ G.budget κ Erdos137.Up.loose := by
  unfold nominal atPlace budget
  simp_rw [expect_sum_comm,← mul_expect,expect_sum_comm]
  exact add_le_add le_rfl (sum_le_sum fun j _ => (G.group j).place_cost hk (ha j))

end Joint.Plan

namespace Multiplex
variable {E X D : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Finite X] [Nonempty X]
  [Fintype D] [DecidableEq D] {A : Env X} (U : Common E) (P : Mux E A Unit D 1)
  {κ : ℝ} {hk : 0 < κ} {Y : Joint.Rows E A}

theorem nominal_target (G : Plan E A)
    (hp : G.rest.Pure) (ha : ∀ j, (G.group j).Admissible)
    (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ g : Factor, ∃ R : Routing (P.grid g n),
        ∀ ε : ℝ, 0 < ε → ∃ ρ : InfinitePlace E → Routing.Radii (P.grid g n),
          ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧ ∃ Q : R.Batch κ T C u ρ,
          Q.Charges U ε ∧ Q.Height U V
            ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
              (G.nominal hk + κ * (Y.test hk).fee + δ + Y.archDebt)) ε) :
    Target U.P Erdos137.Up.loose G Y hk := by
  apply batch_target U P _ G hp hm
  intro V hV δ hδ
  obtain ⟨n,hn⟩ := h V hV δ hδ
  refine ⟨n,fun g => ?_⟩
  obtain ⟨R,hR⟩ := hn g
  refine ⟨R,fun ε he => ?_⟩
  obtain ⟨ρ,hρ⟩ := hR ε he
  refine ⟨ρ,hρ.mono ?_⟩
  rintro T ⟨C,u,hu,Q,hp',hq⟩
  refine ⟨C,u,hu,Q,hp',hq.mono ?_⟩
  rintro k ⟨hk',hc⟩
  refine ⟨hk',hc.trans (add_le_add ?_ le_rfl)⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (G.nominal_le hk ha) le_rfl) le_rfl) le_rfl)
    (sum_nonneg fun s _ => (P.factor g s).property.le)

end Multiplex
end Erdos137.Relative
#print axioms Erdos137.Relative.Joint.Plan.nominal_le
#print axioms Erdos137.Relative.Multiplex.nominal_target
