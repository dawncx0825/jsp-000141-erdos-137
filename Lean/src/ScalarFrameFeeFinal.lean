import ScalarFrameFeeCount

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h ω R : ℝ} {n d G : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

/-- Raw size bounds including angular slack. The number of independent
packets is allowed to grow arbitrarily fast. -/
structure Limits (G : ℕ) (ω R : ℝ) : Prop where
  floor : 48 ≤ R
  same : ∀ j, (S j).mass = ω
  slack : 4*((log G)^2 - log ω) ≤ F.ℓ
  top : t ≤ R
  circuit : CircuitBounds F R
  steps : (ds.length:ℝ) ≤ R
  logp : ∀ a ∈ ds, log a.v.resPrime.val ≤ R
  size : Output.size F.b u + increase ds F.b ≤ R
  count : (markerCount u ds:ℝ) ≤ R * (n * (Fintype.card Q:ℝ))

theorem uniform_price (hw : Windows u ds G) (hl : Limits u ds F G ω R)
    (ht : 0 ≤ t) (hω : 0 < ω) :
    mixedBudget F S (size F.b u) (accumulated u density) (accumulated u correction) ds ≤
      eps G * R^8 * (n * (Fintype.card Q:ℝ) * ω) := by
  have hL : accumulated u load + freshMass ds S ≤ R * (n * (Fintype.card Q:ℝ) * ω) := by
    rw [mass_count u ds hl.same,← mul_assoc R]
    exact mul_le_mul_of_nonneg_right hl.count hω.le
  exact (slack_bound u ds F ht hω hw hl.slack hl.size hL hl.logp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (constant_le F hl.floor hl.circuit hl.top hl.steps) (eps_pos G).le) (by positivity))

theorem price_threshold (m a : ℕ) :
    ∀ᶠ G : ℕ in atTop, eps G * ((G:ℝ)^m)^8 ≤ 1/(G:ℝ)^a := by
  filter_upwards [eventual_price (m*8) a] with G hg
  rw [← pow_mul]
  exact hg _ le_rfl

theorem mixed_cost (hw : Windows u ds G) (hl : Limits u ds F G ω R)
    (ht : 0 ≤ t) (hω : 0 < ω) {ρ : ℝ} (hr : eps G * R^8 ≤ ρ) :
    mixedBudget F S (size F.b u) (accumulated u density) (accumulated u correction) ds ≤
      ρ * (n * (Fintype.card Q:ℝ) * ω) :=
  (uniform_price u ds F hw hl ht hω).trans (mul_le_mul_of_nonneg_right hr (by positivity))

namespace GroupData
variable (g : GroupData K Q n J h)

omit [Fintype ι] [Fintype Z] in
theorem cost (hw : Windows g.u g.ds G) (hl : Limits g.u g.ds g.F G ω R)
    (hω : 0 < ω) {ρ : ℝ} (hr : eps G * R^8 ≤ ρ) :
    g.error ≤ ρ * (n * (Fintype.card Q:ℝ) * ω) := by
  rw [error,budget_eq_mixed]
  exact mixed_cost g.u g.ds g.F hw hl g.ht hω hr

omit [Fintype ι] [Fintype Z] in
theorem eventual_cost (m a : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (g : GroupData K Q n J h) (ω : ℝ),
      Windows g.u g.ds G → Limits g.u g.ds g.F G ω ((G:ℝ)^m) → 0 < ω →
      g.error ≤ 1/(G:ℝ)^a * (n * (Fintype.card Q:ℝ) * ω) := by
  filter_upwards [price_threshold m a] with G hG g ω hw hl hω
  exact g.cost hw hl hω hG

end GroupData
end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms uniform_price
#print axioms price_threshold
#print axioms mixed_cost
#print axioms GroupData.cost
#print axioms GroupData.eventual_cost
