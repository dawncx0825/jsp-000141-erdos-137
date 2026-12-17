import UpChebSweepInput
namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

open ProbeCalculus.BProbe Erdos137.Scalar.Frame.Clear
variable {α β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [IsGalois ℚ K] [Profiles] [Fintype σ] [Nonempty σ] [NeZero n]
    {A : Env X} {B : Env Y} (x : State K σ G (n+n)) (D H : ℝ)
    (F : σ → Split K Λ A B b p t) (s : σ) (C : Menu K α β σ G (n+n))
    (v : FinPlace K) (ρ : σ × Fin n → FinPlace K)
    (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (k : ℕ) (j : Λ)

local notation "m₀" => width p n
local notation "lane" => laneBase (m:=fun _ : Fin G => n+n) p t D x.step
local notation "R₀" => ledger p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "S₀" => scales p (fun i : Fin n => Fin.natAdd n i) C x.history
local notation "W₀" => factors p x
local notation "f₀" => F s
local notation "Φ₀" => fun u => repack p t ((F s).g u)
local notation "ℓ₀" => fun i => ((F i).program x D 0 0 0).Φ
local notation "G₀" => ((F s).program x D 0 0 0).Ψ
local notation "h₀" => evenDepth n H
local notation "step" => ((Fintype.card σ:ℝ)⁻¹ * (H/2))
local notation "endpoints" => level p t x D (H/2+step)
attribute [local instance] nonempty

set_option linter.unusedSectionVars false
theorem active_typed (hc : ∀ i, (F i).Shared (F s)) (i : σ) (a : Fin b × Rows) (z) :
    A.Typed ((F s).c a.1).J ((ℓ₀) i a z) := by
  rw [← (hc i).cuts]
  exact ((F i).program x D 0 0 0).active a z

theorem sameProgram (hc : ∀ i, (F i).Shared (F s)) (M Q : σ → Factor K n) (i : σ) :
    programs (fun a : Fin b × Rows => (F s).c a.1) (fun a => lane a.2)
      h₀ M Q ℓ₀ G₀ (active_typed p t x D F s hc)
      ((F s).program x D 0 0 0).spare i =
    (F i).program x D (M i) (Q i) h₀ := by
  have hg := (hc i).maps
  have hcut := (hc i).cuts
  unfold programs Split.program
  congr 1
  · exact funext fun a => congrFun hcut.symm _
  · exact funext fun a => congrArg (fun z => z.comp (halfCoeffs p t x.mat a.2))
      (congrFun hg.symm _)

theorem step_le (hH : 0 ≤ H) :
    step ∈ Set.Icc 0 (H/2) := by
  have h : (1:ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos (α:=σ)
  exact ⟨by positivity,mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h)⟩

end
end Erdos137.Calibration.Edge.Half
#check Erdos137.Calibration.Edge.Half.Digits
#check Erdos137.Calibration.Edge.Half.Wide
#check Erdos137.Calibration.Edge.Half.PriorReads
#check Erdos137.Calibration.Edge.Half.ActiveReads
#check Erdos137.Calibration.Edge.Half.Orbit
#print axioms Erdos137.Calibration.Edge.Half.sameProgram
