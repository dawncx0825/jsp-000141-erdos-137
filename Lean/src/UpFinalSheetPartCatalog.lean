import UpFinalSheetPartNominal
set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000

namespace Catalog
variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype I]
  {X Z G M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
  {t : ℝ} {V U : I → Actual E} {fee : I → ℝ}
  {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) (B : Signals I E X Z G)

structure Blueprint where
  e : ℝ
  H : B.J × I → ℝ
  f : Parts X Z → Sector
  J : Sector
  hf : fixed B f
  hj : J.mass = B.ω₀
  full : B.H = (G:ℝ)^300
  low : ∀ i, (G:ℝ)^250 ≤ H i
  small : e < 1
  levels : ∀ i : Parts X Z, ∀ n : ℕ, portion i = 1/(2:ℝ)^n →
    (Calendar.pad G).z ≤ (1-e)^n ∧ levelTop ((G:ℝ)^250) n ≤ B.H
  ι : Type
  [enum : Fintype ι]
  factory : Factory E ι (B.J × I) (batch G) e H portion (fun l _ => f l) 0 univ J

attribute [instance] Blueprint.enum


variable (P : Blueprint B) (F : (MarkIndex B.J I X Z) → Type) [∀ j, Fintype (F j)]
    {β : Type} (d : β → Band) (r : β → Parts X Z)
    (slot : ∀ j, F j → β) (σ : ∀ j, F j → Gal(E/ℚ))

/-- Old entries are indexed by their actual fibers. New entries by their nominal labels. -/
def sheet : Sheet A G where
  B := B
  e := P.e
  H := P.H
  f := P.f
  J := P.J
  hf := P.hf
  hj := P.hj
  full := P.full
  low := P.low
  small := P.small
  levels := P.levels
  ι := P.ι
  F := P.factory
  ids := Entries (MarkIndex B.J I X Z) (Fin (Calendar.batch G)) F (Nominal B hζ V U fee D A)
  key := Sum.elim Sigma.fst Sigma.fst
  tier := Sum.elim (fun z => z.2.1) (fun z => z.2.1)
  act := Sum.elim (fun z => σ z.1 z.2.2) (fun z => z.2.2.1)
  core := Sum.elim (fun z => d (slot z.1 z.2.2))
    (fun z => nominalBand B hζ V U fee D A z.1 z.2.2)
  old := old (MarkIndex B.J I X Z) (Fin (Calendar.batch G)) F (Nominal B hζ V U fee D A)
  labels := labels (MarkIndex B.J I X Z) (Fin (Calendar.batch G)) F (Nominal B hζ V U fee D A)
  new := by
    rintro ⟨(z|z),hz⟩
    · simp [old] at hz
    exact ⟨rfl,rfl,rfl,rfl⟩

set_option quotPrecheck false
local notation "Mk" => MarkIndex B.J I X Z
local notation "K₀" => Fin (Calendar.batch G)
local notation "Nm" => Nominal B hζ V U fee D A
local notation "S" => sheet A B P F d slot σ

/-- The same repeated time can be used by several Galois labels.
Count the actual old entries in each fiber instead of requiring distinct slots. -/
def placement {θ : ℝ} (ht : B.κ = exp (-θ))
    (hp : ∀ j u, r (slot j u) = j.2.2)
    (hv : ∀ j, (∑ u, (d (slot j u)).len) = B.old j.1 j.2.2)
    (hw : ∀ j : Mk, |B.old j.1 j.2.2| ≤ (G:ℝ)^80/2)
    (hc : ∀ j, 4*(Fintype.card (F j):ℝ) ≤ (G:ℝ)^80) :
    (S).Placement d r θ where
  time := ht
  slot := fun i =>
    let z := decoded Mk K₀ F Nm i
    slot z.1 z.2.2
  part := by
    rintro ⟨(⟨j,k,u⟩|z),hz⟩
    · exact hp j u
    · change Sum.inr z ∈ old Mk K₀ F Nm at hz
      simp [old] at hz
  band := by
    rintro ⟨(⟨j,k,u⟩|z),hz⟩
    · rfl
    · change Sum.inr z ∈ old Mk K₀ F Nm at hz
      simp [old] at hz
  width := hw
  volume := by
    intro j k
    refine (fiber_sum (F:=F) (N:=Nm) j k (S).key (S).tier
      (fun _ => rfl) (fun _ => rfl) (fun i => ((S).core i).len)).trans (hv j)
  count := by
    intro j k
    have hh := fiber_sum (F:=F) (N:=Nm) j k (S).key (S).tier
      (fun _ => rfl) (fun _ => rfl) (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hh
    refine (congrArg (fun x : ℝ => 4*x) hh).le.trans (hc j)

end Catalog
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.Catalog.sheet
#print axioms Erdos137.FinalSheetAssembly.Catalog.placement
