import UpReservePacket
namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)


variable [Nonempty (Word m)] (d : Word m → ℝ) (H : ℝ) (k : ℕ)

open Real
variable (β : Type) [Fintype β]
def wordCuts (u : Fin b × Word m) := c u.1

def reserveLetters := each β (primed M Φ)
include ha in
theorem reserve_typed (u : Fin b × Word m) :
    (family β A).Typed (wordCuts (m:=m) c u).I (reserveLetters M Φ β u) :=
  each_typed (c:=wordCuts c) (f:=primed M Φ) (primed_typed M c Φ ha) β u

def packetScale (m : P → ℕ) (b : ℕ) (ω : ℝ) := b * (Fintype.card (Word m):ℝ) * ω
def normalized (ω base : ℝ) (l : ℕ) := measured M c Φ ha
  (T + rawPrefix c Φ ha H l) W₀ ω (base + H * (Module.finrank ℚ K * log l))

theorem residual_exact (hM : ∀ i, IsUnit (M i)) (ω base : ℝ) (p : ℕ → Word m → ℝ) :
    residualCost W₀ (copies β T) (reserve_typed M c Φ ha β) (fun j => d j.2) H
      p d base (packetScale m b ω) k =
    Nat.card β * discrepancy (p k) (normalized M c Φ ha T W₀ H ω base k) d := by
  unfold residualCost
  have he : W₀.C.cost (copies β T + footing (reserve_typed M c Φ ha β) (fun j => d j.2) H k) =
      Nat.card β * W₀.C.cost (pack M c Φ ha (T + rawPrefix c Φ ha H k) d) :=
    (cost_foot W₀ T (c:=wordCuts c) (f:=primed M Φ) (primed_typed M c Φ ha)
      (fun j => d j.2) H k β).trans
        (congrArg ((Nat.card β:ℝ) * ·) (primed_cost M c Φ ha T W₀ d H k hM))
  rw [he]
  unfold packetScale trend discrepancy normalized measured
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.residual_exact

