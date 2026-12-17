import UpTensorBounds
import UpReservePrime
import UpReserveCopies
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
def primed (j : Fin b × Word m) := wordForm M (Φ j.1) j.2

include ha in
theorem primed_typed (j : Fin b × Word m) : A.Typed (c j.1).I (primed M Φ j) :=
  pack_typed M c Φ ha j.1 j.2

def rawPrefix := ∑ u, ∑ j, Test.tap
  ⟨c u,datum (Φ u) j,(ha u j).mono (c u).le,k⟩ H

def primedTaps (t : Word m → ℝ) (k : ℕ) :=
  taps₁ (c:=fun j : Fin b × Word m => c j.1) (f:=primed M Φ)
    (primed_typed M c Φ ha) (fun j => t j.2) k

theorem primed_prefix (hM : ∀ i, IsUnit (M i)) {κ : ℝ} (L : ScaledModel v κ) :
    (primedTaps M c Φ ha (fun _ => H) k).read L = (rawPrefix c Φ ha H k).read L := by
  simp only [primedTaps,taps₁,Fintype.sum_prod_type,rawPrefix,Test.read_sum,Test.read_tap]
  exact sup_congr rfl fun u _ =>
    prime_taps M L (c u) (Φ u) hM (fun j => (ha u j).mono (c u).le) H k

theorem primed_cost (hM : ∀ i, IsUnit (M i)) :
    W₀.C.cost (T + (primedTaps M c Φ ha d 0 + primedTaps M c Φ ha (fun _ => H) k)) =
    W₀.C.cost (pack M c Φ ha (T + rawPrefix c Φ ha H k) d) := by
  refine W₀.C_transfer.cost_congr fun L => ?_
  rw [Test.read_add,Test.read_add,primed_prefix M c Φ ha H k hM L,sup_comm _ ((rawPrefix ..).read L),
    ← sup_assoc,← Test.read_add,← Test.read_add]
  simp only [primedTaps,taps₁,Fintype.sum_prod_type]
  rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.primed_cost
