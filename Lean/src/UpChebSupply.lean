import UpChebPanel
import UpChebComplete
import GeomPosted
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.JetBounds.LocalJets

namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone WindowPrice
open Erdos137.Up Erdos137.Relative Erdos137.PrimeSplit
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical Topology
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E] [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2=3)
  {J Z : Type} [Fintype J] [Fintype Z]
  {t : ℝ} (m : Mesh t) (C : ↥m.s → ℕ) (B : Gal(E/ℚ) → ↥m.s → ℕ)
  {n : ℕ} (V : J → Gal(E/ℚ) → ↥m.s → ℕ)
  {R : Reading E} (P : Joint.Common E) (M : Joint.Markers loose R)
  (W : ∀ i : Idx Z J, Bundle E (Fin (rank n i)) R.env)
  (z : Fin 2 → 𝓞 E) {B₀ : Band} {δ : ℝ}

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => rate (Z:=Z) m B C V F n

theorem rates (n : ℕ) (F : Type) [Field F] [NumberField F] [Algebra F E] :
    ∀ k : Idx Z J, 0 ≤ rate m B C V F n k := by
  have h₀ (l : ↥m.s → ℕ) : 0 ≤ nominal m E l :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (m.band i).width_pos.le)
      (Nat.cast_nonneg _)
  have h₁ (l : Gal(E/ℚ) → ↥m.s → ℕ) : 0 ≤ allRate m l E :=
    sum_nonneg fun i _ => h₀ (l i)
  rintro (k|⟨k,j⟩)
  · exact add_nonneg (h₁ B) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₀ C)) zero_le_two))
  · exact h₁ (V j)

include h in
set_option maxHeartbeats 900000 in
theorem supply [IsTotallyComplex E]
    (hp : Multiplex.Posted.Realization P R.κ R.κ_pos)
    (hS : baseSupport E a ⊆ R.S)
    (hI : ∀ i, m.band i ≤ B₀) (hδ : 0 < δ)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (ha : Family.arranged M W (H fl n) (w fl n))
    (hd : R.discounted = M.G.test + Family.taps W Δ)
    (hmain : allRate m B E+n*halfRate m C E Gal(E/F) ≠ 0)
    (hs : ∀ v ∉ R.S, normal F v z (algebraMap K E q) → ∀ b, b ∈ Set.Ioc (0:ℝ) 1 →
      fed m B C z V W F v b δ) : R.Supplies P.P := by
  letI := Jets.jets E
  have hlow := Jets.lower E (Jets.prisms E)
  refine Family.supplies P.P M W (H fl n) (w fl n) B₀ δ
    (fun v => normal F v z (algebraMap K E q)) Δ (rates m C B V n F) ha hd
    hδ (almost F z _ hz) ?_ (Multiplex.Posted.price M.G R.κ_pos P hp M.pure M.admissible)
  refine .of_forall fun ε he => ?_
  have hc := complete_cover h hr R.S hS m C B n V he
  obtain ⟨g,hg,hg'⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0))).exists
  refine ⟨g,hg',Family.cover_mono (hg hg') ?_⟩
  intro σ D h'
  exact together σ m B C z (algebraMap K E q) fl V W hlow hI hδ hu
    (fun j v b L _ => Family.tap_read M W _ _ ha j b) hs hmain h'

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.supply
