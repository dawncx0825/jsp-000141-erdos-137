import GeomTariffProbe
import GeomTariffCancel

/- Conditional joint comparison for the exact auxiliary star.
   The finite and infinite estimates concern the same field, zoom,
   the same sensor family, and the same finite set of places.
   The corrections are computed from the actual denominators and
   state-one radii. No free additive transfer constants occur. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Finset NumberField Newton
open scoped BigOperators Classical
variable {E : Type} [Field E] [NumberField E] {X : Type} [Finite X] [Nonempty X]
  {A : Env X} {κ : ℝ}

attribute [local instance] Probe.field Probe.char Probe.alg Probe.fx Probe.nx Probe.fi Probe.fj
def Probe.localLoss (D : Probe E κ) (v : FinPlace E) :=
  D.S.mean v (κ / D.b) (D.S.loss D.R.trial (PowerPrice.extend D.X D.w 0))

structure Checks (P : WindowPrice.System E) (f : ℕ → ℝ → ℝ)
    (G : Plan E A) (Y : Rows E A) (hk : 0 < κ)
    (V : Finset (FinPlace E)) (ε : ℝ) where
  D : Probe E κ
  thermal : ∀ v ∈ V,
    let T := G.test + Y.test hk
    D.copies * (P.C.cost T - (P.W v κ).cost T + Y.finiteDebt v) ≤
      D.localLoss v + D.copies * ε
  shifted :
    let T := G.test + Y.test hk
    D.shifted ≤ D.copies * (P.C.cost (T.discount κ) - P.C.cost T) +
      D.correction + D.copies * ε
  charges :
    D.norms + D.penalty V + D.correction ≤
      D.copies * (G.budget κ f + κ * (Y.test hk).fee + Y.archDebt + ε)

variable {P : WindowPrice.System E} {f : ℕ → ℝ → ℝ} {G : Plan E A} {Y : Rows E A}
  {hk : 0 < κ} {V : Finset (FinPlace E)} {ε : ℝ}

theorem Checks.finite_bound (H : Checks P f G Y hk V ε) (hv : (Y.test hk).Covered V) :
    let T := G.test + Y.test hk
    H.D.copies * ((∑ v ∈ V, v.place.weight * (P.C.cost T - (P.W v κ).cost T)) +
      Y.archDebt) ≤ H.D.debit V + mass V * (H.D.copies * ε) := by
  dsimp only
  rw [← Y.cancel hk hv, ← sum_add_distrib, Finset.mul_sum]
  unfold mass
  rw [Finset.sum_mul, Probe.debit, Hermite.Wired.debit, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_add, mul_left_comm (H.D.copies:ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (H.thermal v hv) v.place.weight_pos.le

theorem Checks.estimate [IsTotallyComplex E] (H : Checks P f G Y hk V ε)
    (hv : (Y.test hk).Covered V) :
    let T := G.test + Y.test hk
    (∑ v ∈ V, v.place.weight * (P.C.cost T - (P.W v κ).cost T)) ≤
      P.C.cost (T.discount κ) - P.C.cost T + (G.budget κ f + κ * (Y.test hk).fee) +
      (mass V + 2) * ε := by
  have hn : 0 < (H.D.copies:ℝ) := by exact_mod_cast H.D.many
  have h₁ := H.finite_bound hv
  have h₂ := H.shifted
  dsimp only at h₁ h₂ ⊢
  apply le_of_mul_le_mul_left _ hn
  linear_combination h₁ + H.D.bound hk V + h₂ + H.charges

theorem target_of_checks [IsTotallyComplex E]
    (h : ∀ W : Finset (FinPlace E), (G.test + Y.test hk).Covered W →
      ∀ δ : ℝ, 0 < δ → Nonempty (Checks P f G Y hk W δ)) :
    Target P f G Y hk := by
  intro W hw
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hm : 0 ≤ mass W := sum_nonneg fun v _ => v.place.weight_pos.le
  have hp : 0 < mass W + 2 := by positivity
  obtain ⟨H⟩ := h W hw _ (div_pos hδ hp)
  have he := H.estimate ((WindowPrice.Test.all_add ..).mp hw).2
  simpa only [mul_div_cancel₀ _ hp.ne'] using he

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.target_of_checks
