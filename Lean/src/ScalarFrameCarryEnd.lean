import ScalarFrameCarryPrefix
import ScalarFrameCarryFlow
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}
namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)
variable {Q : Type} [Fintype Q] {J : Sector} {u : Fin n → ℕ} {m : ℕ} {t : ℝ}


variable {B : WindowPrice.System K} {p w : Page K Q n J} {a b α β : ℝ} [NeZero m]

def logSize : ℝ := ∑ i, D i * ((c.v i).f * log (c.v i).resPrime.val)

theorem card_all (Q : Type) [Fintype Q] : log (Nat.card (Q → c.Global hp D)) =
    Fintype.card Q * c.logSize D := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Q),Nat.cast_pow,Real.log_pow,c.capacity hp D]
  rfl

open SectorTap Jets Profile
include hp in
theorem carry_full [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    (lower : Lower K) (h : c.Moduli D u) (hu : ∀ j, u j ≠ 0)
    (hm : ∀ i, m ∣ u i) (hd : α ≤ β)
    (hj : Route B (ask K Q n J u β) p w a)
    (red : Opening B (p.marker + outputs (ask K Q n J u β) p.typed)
      (p.base + J.mass*β*(Fintype.card Q * c.logSize D) - b)) :
    J.mass * (α * (Fintype.card Q * c.logSize D) +
      (β-α) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m α β + b + a := by
  letI := c.finite hp D
  obtain ⟨φ,hφ,he⟩ := c.first hp D h hm Q
  rw [← c.card_all hp D Q] at red ⊢
  exact hj.from_carry lower (c.all hp D Q) φ hφ he hd (c.coded hp D h hu) red

end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
