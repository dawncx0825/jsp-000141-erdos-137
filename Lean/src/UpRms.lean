import UpCurrent
import GeomSpacing

namespace Erdos137.Up.Current
open OAI.NumberTheory.Beal Cone WindowPrice Finset NumberField Erdos137.Relative.Joint Real
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {b : ℕ} {ω : ℝ} (C : Current E A b ω) (i : Fin b) (g : Gal(E/ℚ))
  [Finite X]

def signalEnergy :=
  letI := Fintype.ofFinite X
  𝔼 σ : E →+* ℂ, 𝔼 x, ‖σ (C.signal i x : E)‖^2

theorem signalEnergy_nonneg : 0 ≤ C.signalEnergy i := by
  let _ := Fintype.ofFinite X
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem energy_cap {Y : ℝ} (hr : C.square ≤ Y^2) :
    C.signalEnergy i ≤ Y^2 * b := by
  change (𝔼 i, C.signalEnergy i) ≤ _ at hr
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin] at hr
  have hb : 0 < (b:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  exact (single_le_sum (fun j _ => C.signalEnergy_nonneg j) (mem_univ i)).trans
    ((div_le_iff₀ hb).mp hr)

def mark := Win.marker (C.I i) _ ((C.typed i).post (act g))

theorem rms_eq : (C.mark i g).rms = log (1 + C.signalEnergy i) / 2 := by
  let _ := Fintype.ofFinite X
  have h := Fintype.expect_equiv (Batch.permute g)
    (fun σ : E →+* ℂ => 𝔼 x, ‖σ (g (C.signal i x : E))‖^2)
    (fun σ : E →+* ℂ => 𝔼 x, ‖σ (C.signal i x : E)‖^2) (fun _ => rfl)
  simp [Win.rms,mark,Win.marker,Cut.full,act,signalEnergy]
  exact congrArg (fun v => log (1+v)) h

theorem rms_cap {Y : ℝ} (hr : C.square ≤ Y^2) :
    (C.mark i g).rms ≤ log (1 + Y^2*b) / 2 := by
  rw [rms_eq]
  have he := C.signalEnergy_nonneg i
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (add_le_add le_rfl (C.energy_cap i hr))) zero_le_two

end
end Erdos137.Up.Current
#print axioms Erdos137.Up.Current.rms_cap
