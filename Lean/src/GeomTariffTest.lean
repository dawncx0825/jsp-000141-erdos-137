import GeomTariffRows

/- Fix the paid marker plan *before* choosing the approximation.
   The only auxiliary commands are windows. The pure plan, including
   old markers, is left untouched by the archimedean discount. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Real
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {κ : ℝ} {f : ℕ → ℝ → ℝ}

def append (G : Plan E A) (Y : Rows E A) (hk : 0 < κ) : Plan E A :=
  {G with rest := G.rest + Y.test hk}

theorem append_test (G : Plan E A) (Y : Rows E A) (hk : 0 < κ) :
    (append G Y hk).test = G.test + Y.test hk := by
  exact add_right_comm G.rest (Y.test hk) (∑ i, (G.group i).test)

theorem append_discount (G : Plan E A) (h : G.rest.Pure) (Y : Rows E A) (hk : 0 < κ) :
    (G.test + Y.test hk).discount κ = G.test + ∑ i,
      Test.win (Y.W i) ((Y.D i).scale κ hk) (Y.top i - Y.saving i) := by
  rw [map_add,(Rows.pure_group G h).discount,Y.discount]

variable [Finite X] [Nonempty X]

omit [Nonempty X] in
theorem append_budget (G : Plan E A) (Y : Rows E A) (hk : 0 < κ) (f : ℕ → ℝ → ℝ) :
    (append G Y hk).budget κ f = G.budget κ f + κ * (Y.test hk).fee := by
  change κ * (G.rest + Y.test hk).fee + (∑ i, (G.group i).cost κ f) = _
  rw [map_add,mul_add]
  exact add_right_comm _ _ _

def Target (P : WindowPrice.System E) (f : ℕ → ℝ → ℝ)
    (G : Plan E A) (Y : Rows E A) (hk : 0 < κ) : Prop :=
  WindowPF P κ (G.test + Y.test hk) (G.budget κ f + κ * (Y.test hk).fee)

theorem target_of_pays {P : WindowPrice.System E} (h : Pays P f)
    (G : Plan E A) (ha : ∀ i, (G.group i).Admissible) (Y : Rows E A) (hk : 0 < κ) :
    Target P f G Y hk := by
  rw [Target,← append_test,← append_budget]
  exact h κ hk _ ha

theorem target_ordinary (P : WindowPrice.System E)
    (G : Plan E A) (hg : G.count = 0) (Y : Rows E A) (hk : 0 < κ) (f : ℕ → ℝ → ℝ) :
    Target P f G Y hk := by
  rw [Target,← append_test,← append_budget]
  exact ordinary_plan hk (append G Y hk) hg f

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.append_discount
#print axioms Erdos137.Relative.Joint.target_of_pays
#print axioms Erdos137.Relative.Joint.target_ordinary
