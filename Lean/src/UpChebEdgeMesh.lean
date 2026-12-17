import UpChebEdgePrice
import UpJetRateLedger
import UpJetRateTotals

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Price.D5 Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K σ : Type} [Field K] [NumberField K] {G n : ℕ} {t : ℝ}

/-- All sites and all candidates use one physical mesh. -/
structure Grid (G : ℕ) (σ : Type) (t : ℝ) where
  U : Finset (Fin G × σ)
  full : ∀ p s, (p,s) ∈ U
  shift : Fin G × σ → ℕ
  band : Fin G × σ → Band
  cover : Band
  bound : ∀ k ∈ U, band k ≤ cover
  apart : (U : Set (Fin G × σ)).Pairwise fun k l =>
    Disjoint (band k : Set ℝ) (band l : Set ℝ)
  wide : ∀ k ∈ U, (band k).lo * t ≤ (band k).hi

namespace Grid
variable (J : Grid G σ t) (d : Mesh t) {N : ℕ}
  (ask : Gal(K/ℚ) × ↥d.s → Fin n → ℕ) (hask : ∀ a j, ask a j ≤ N)
  (weight : Fin n → ℝ) (r : (K →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
  (h : History G σ) (p : Fin G) (s : σ)
set_option quotPrecheck false

def menu : Menu K (Gal(K/ℚ) × ↥d.s) (Fin G × σ) σ G n where
  R := meshLedger d J.U Prod.fst J.shift J.band J.cover J.bound J.apart J.wide (fun _ _ _ => 0)
  N := N
  ask := fun u z => if u.2 = z then ask else 0
  cap := by
    intro u _ z a _ l
    split
    · exact hask a l
    exact Nat.zero_le _
  weight := fun _ _ => weight
  r := r
  pos := hr

local notation "C" => menu J d ask hask weight r hr
local notation "new₀" => Function.update h p (some s)
local notation "R₀" => (C).ledger new₀

theorem order_here : (R₀).q (p,s) = ask := by
  rw [(C).active h p s (p,s) rfl]
  simp only [menu,ite_true]

theorem order_else :
    ∀ u ∈ (R₀).U, u ≠ (p,s) → (R₀).pos u = p →
    ∀ a ∈ (R₀).slots u, ∀ j, (R₀).q u a j = 0 := by
  intro u _ hne he a _ j
  have hn : u.2 ≠ s := fun h => hne (Prod.ext he h)
  rw [(C).active h p s u he]
  simp [menu,hn]

theorem paid (j : Fin n) :
    (C).credit new₀ p j = ∑ a, (ask a j:ℝ) * (d.band a.2).len := by
  rw [← (C).jet_credit new₀ (fun _ => 1) p rfl,
      localJet_one (R₀) (fun _ => 1) p (p,s) (J.full p s) rfl
        (J.order_else d ask hask weight r hr h p s) j,
      J.order_here d ask hask weight r hr h p s]
  change (∑ a : Gal(K/ℚ) × ↥d.s, pivotSum (1 : Factor K n) (selectors K (ask a)) N j *
    ((d.band a.2).scale (J.band (p,s)).lo (J.band (p,s)).pos).len) = _
  exact sum_congr rfl fun a _ => by
    rw [pivot_one _ _ (hask a),Band.len_scale]

theorem active_scale (τ : K →+* ℂ) (j : Fin n) :
    (C).scale new₀ τ p j =
      Real.exp (weight j + (∑ a, (ask a j:ℝ) * (d.band a.2).len)/Module.finrank ℚ K) := by
  unfold Menu.scale
  rw [J.paid d ask hask weight r hr h p s]
  rfl

end Grid
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Grid.paid
#print axioms Erdos137.Calibration.Edge.Grid.active_scale
