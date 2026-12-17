import GeomMuxZoom
import GeomMuxDebt
import GeomTariffTarget

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/WindowPrice/ProtocolBounds.lean.
   These two estimates both use U.S and its particular zoom. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice WindowPrice.Pool Joint NumberField Finset Filter
open scoped Classical BigOperators
variable {E X D : Type} [Field E] [NumberField E] {A : Env X} {κ : ℝ}
  [Finite X] [Nonempty X] [Fintype D] (U : Common E) (P : Mux E A Unit D 1)
  {t : Test E A} (m : P.Match t)

private lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (U.Z.coldLab U.P.v₀) δ =
      g.val * P.cost (frozen U.Z U.P.v₀ g) δ := by
  rw [frozen, (U.protocol P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma stretch_v (g : Factor) (v : FinPlace E) (hk : 0 < κ) (z : U.Z.Z v κ) :
    (P.stretch g).cost (U.Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm U.Z v hk g z) 0 := by
  rw [scaledWarm, (U.protocol P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

variable [DecidableEq D] (g : Factor) (n : ℕ)

section
include m

theorem cold_grid :
    (P.grid g n).cost (U.Z.coldLab U.P.v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen U.Z U.P.v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (sum_congr rfl fun s _ => ?_)
  rw [stretch U P, m.cost₀]

theorem warm_grid (v : FinPlace E) (hk : 0 < κ) :
    U.Z.mean v κ (fun z => (P.grid g n).cost (U.Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal U.Z v hk (P.factor g s)).cost t := by
  have eq (z : U.Z.Z v κ) :
      (P.grid g n).cost (U.Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm U.Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (sum_congr rfl fun s _ => ?_)
    rw [stretch_v U P,m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl

theorem discount_grid (hk : 0 < κ) :
    (P.grid g n).cost (U.Z.coldLab U.P.v₀) ((P.grid g n).discount κ) -
        (P.grid g n).cost (U.Z.coldLab U.P.v₀) 0 ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * U.coldGap t κ (P.factor g s) := by
  have := Joint.allProfiles
  simp only [Common.coldGap,mul_sub,sum_sub_distrib]
  rw [cold_grid U P m g n]
  refine sub_le_sub ((P.cost_grid g _ (P.discount κ) n).trans_le (sum_le_sum fun s _ => ?_)) le_rfl
  rw [stretch U P]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le

end

theorem thermal_grid (V : Finset (FinPlace E)) (hk : 0 < κ) (hp : t.Pure)
    (Y : Joint.Rows E A) (hm : Exact P (t + Y.test hk)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ k in U.Z.U, ∀ v ∈ V,
      (∑ s : Mux.WindowProtocol D n,
        (P.factor g s).val * U.localGap (t + Y.test hk) v hk (P.factor g s)) +
        (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * Y.finiteDebt v ≤
          loss (P.grid g n) U.S v κ T (U.Z.b k) + ε := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  filter_upwards [transfer (P.grid g n) U.Z hs U.P.v₀ V hk he] with T hT
  filter_upwards [hT] with k h
  intro v hv
  refine le_trans ?_ (h v hv)
  rw [cold_grid U P hm.toMatch g n,warm_grid U P hm.toMatch g n v hk]
  simp only [Common.localGap,mul_sub,sum_sub_distrib]
  exact add_le_add le_rfl (debt_le P g n v hk t hp Y hm)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.discount_grid
#print axioms Erdos137.Relative.Multiplex.thermal_grid
