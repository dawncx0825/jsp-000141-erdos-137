import GeomPaintEval

/- A single set of coefficients works for all later choices of the
   reserve and the valuation schedule. None of the four polynomial
   families is re-approximated after the reserve is set. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Filter Real
open scoped Classical Topology
variable {K X D I : Type} [Field K] [NumberField K]
    [Fintype D] [DecidableEq D] {A : Env X} {n : ℕ}
    {c : I ↪ D} {P : Mux K A Unit D 1} {g : Factor}
    {w r : Axes c n → ℝ} {M ε κ : ℝ} {σ : K →+* ℂ}

omit [NumberField K] in
theorem blank (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor) (n : ℕ) :
    SheetOrder (n := n) c P g (fun _ => 0) 0 :=
  fun _ => ⟨fun _ => le_rfl,le_rfl,by simp [Node.allowance],by simp [Node.allowance]⟩

namespace Recipe
abbrev Blank (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor) (n : ℕ) :=
  ∀ q, Recipe (blank c P g n) q
variable {F : Blank c P g n} (B : ∀ q, Painted (F q) σ r ε)
    (f : K →+* K) (v : FinPlace K) (h : SheetOrder c P g w M)

def resetOrder (h : SheetOrder c P g w M) (F : Blank c P g n) (q : ℕ) :
    Recipe h q :=
  ⟨(F q).U,(F q).L,(F q).order,(F q).N,(F q).Z,(F q).row,(F q).deg,(F q).h,(F q).v⟩

def reindex (h : SheetOrder c P g w M) (q : ℕ) : Painted (resetOrder h F q) σ r ε :=
  ⟨(B q).main,(B q).side,(B q).send,(B q).add⟩

theorem reusable : (device B f).Valid P g v w M h :=
  device_valid (reindex B h) f v

include h in
theorem echo_reusable : (echo B).Valid v w M := echo_valid (reindex B h) v

def Sharp (σ : K →+* ℂ) (r : Axes c n → ℝ) (ε M κ : ℝ) (J : Node.Pol (Axes c n)) (Q : Ink c n K) :=
  ∀ z : Option (Axes c n) → ℂ, (∀ i, ‖z (some i)‖ ≤ r i) → ‖z none‖ ≤ exp (-M/κ) →
    ‖MvPolynomial.eval₂Hom σ z Q - MvPolynomial.eval (z ∘ some) J‖ < ε

omit [NumberField K] [Fintype D] [DecidableEq D] in
theorem sharp {J : Node.Pol (Axes c n)} {Q : Ink c n K}
    (hk : 0 < κ) (h : Close σ r ε J Q) :
    ∀ᶠ M in atTop, Sharp σ r ε M κ J Q := by
  obtain ⟨η,hη,he⟩ := h
  have ht : Tendsto (fun M : ℝ => -M/κ) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hk)
  filter_upwards [(tendsto_exp_atBot.comp ht).eventually (gt_mem_nhds hη)] with M hm
  exact fun z hz he' => he _ hz (he'.trans (le_of_lt hm))

omit [NumberField K] in
theorem close_all (hk : 0 < κ) :
    ∀ᶠ M in atTop, ∀ q : ℕ, q < last D n + 2 →
      (∀ i k, Sharp σ r ε M κ
        ((F q).N.transmitted (F q).U (F q).L (F q).Z (F q).t.d (F q).deg i k)
        ((device B f).wire q i k)) ∧
      (∀ i j, Sharp σ r ε M κ ((F q).side i j) ((device B f).side q i j)) ∧
      (∀ i k, Sharp σ r ε M κ ((F q).send i k) ((echo B).send q i k)) ∧
      (∀ i j, Sharp σ r ε M κ ((F q).add i j) ((echo B).add q i j)) := by
  simp_rw [← mem_range]
  apply (eventually_all_finset _).mpr
  intro q _
  exact (eventually_all.mpr fun i => eventually_all.mpr fun k =>
      sharp hk (wire_close B f q i k)).and
    ((eventually_all.mpr fun i => eventually_all.mpr fun j =>
      sharp hk ((B q).side i j).close).and
    ((eventually_all.mpr fun i => eventually_all.mpr fun k =>
      sharp hk ((B q).send i k).close).and
     (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      sharp hk ((B q).add i j).close)))

end Recipe
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.reusable
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.echo_reusable
#print axioms Erdos137.Relative.Multiplex.Clock.Recipe.close_all
