import ScalarFrameOutputGroup
import UpChebRealFiller
import OAI.NumberTheory.Transcendence.Arith.Place.Product

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators
noncomputable section

/-- Width compensates for the divergence of psi at short log intervals. -/
theorem width_psi (D : Band) :
    D.width * WindowPrice.psi (D.lo/D.hi) ≤ 2 / D.lo := by
  let z := D.lo / D.hi
  have h₀ : 0 < z := div_pos D.pos D.hi_pos
  have h₁ : z < 1 := (div_lt_one D.hi_pos).mpr D.lt
  have hs : 0 < 1-z := sub_pos.mpr h₁
  have hm (x : ℝ) (hp : 0 < x) : -x*log x ≤ 1-x := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
    linarith only [h]
  have hw : D.lo * D.width = 1-z := by
    change D.lo * (1 / D.lo - 1 / D.hi) = 1 - D.lo / D.hi
    field_simp [D.pos.ne',D.hi_pos.ne']
  rw [le_div_iff₀ D.pos,mul_comm,← mul_assoc,hw]
  change (1-z) * WindowPrice.psi z ≤ 2
  unfold WindowPrice.psi
  rw [← mul_div_assoc,mul_sub (1-z) _ (_ / (1-z)),mul_div_cancel₀ _ hs.ne']
  have he := mul_le_mul_of_nonneg_left Real.one_half_lt_eulerMascheroniConstant.le hs.le
  linarith only [hm z h₀,hm (1-z) hs,he,h₀]

def load (J : Sector) (_ : Band) := J.mass

theorem rates {κ δ : ℝ} (hk : 0 < κ) (J : Sector) (D : Band)
    (h : κ ≤ δ * D.lo) :
    κ * density J D ≤ δ * load J D ∧ κ * correction J D ≤ 2 * (δ * load J D) := by
  have hb : κ / D.lo ≤ δ := (div_le_iff₀ D.pos).mpr h
  have hw : D.width ≤ 1 / D.lo :=
    sub_le_self _ (one_div_nonneg.mpr D.hi_pos.le)
  constructor
  · calc
      _ = J.mass * (κ * D.width) := by unfold density; ring
      _ ≤ J.mass * (κ * (1 / D.lo)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hk.le) J.mass_pos.le
      _ = κ / D.lo * J.mass := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb J.mass_pos.le
  · calc
      _ = J.mass * κ * (D.width * WindowPrice.psi (D.lo / D.hi)) := by
        unfold correction density; ring
      _ ≤ J.mass * κ * (2 / D.lo) := mul_le_mul_of_nonneg_left (width_psi D)
        (mul_nonneg J.mass_pos.le hk.le)
      _ = 2 * (κ / D.lo * J.mass) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb J.mass_pos.le)
        (by norm_num)

/-- The geometric factor exp(-G/2) is already smaller than the padding. -/
theorem spaced (G : ℕ) (hg : (log G)^2 ≤ (G:ℝ)/2)
    {M : ℝ} (hM : 0 < M) (D : Band) (hs : log M + G ≤ log D.lo) :
    M * exp ((G:ℝ)/2) ≤ eps G * D.lo := by
  apply (Real.log_le_log_iff (mul_pos hM (Real.exp_pos _))
    (mul_pos (eps_pos G) D.pos)).mp
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne',
    Real.log_mul (eps_pos G).ne' D.pos.ne',eps,Real.log_exp,Real.log_exp]
  linarith

variable {K ι P Q : Type} [Field K] [NumberField K] {S : ι → Sector}
  {t δ : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} [Fintype ι]
  (u : Tape K ι S t) (a : Pass K ι p t)

theorem old_rates (hk : ∀ i, a.κ ≤ δ * (u.bands i).lo) :
    a.κ * accumulated u density ≤ δ * accumulated u load ∧
    a.κ * accumulated u correction ≤ 2 * (δ * accumulated u load) := by
  simp only [accumulated,Finset.mul_sum]
  exact ⟨sum_le_sum fun i _ => (rates a.pos _ _ (hk i)).1,
    sum_le_sum fun i _ => (rates a.pos _ _ (hk i)).2⟩

theorem new_rates (a' : Pass K ι p t)
    (hk : ∀ j i k, a'.κ ≤ δ * (a.tiles.B j i k).lo) :
    a'.κ * additional a S density ≤ δ * additional a S load ∧
    a'.κ * additional a S correction ≤ 2 * (δ * additional a S load) := by
  simp only [additional,Finset.mul_sum]
  exact ⟨sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun k _ =>
    (rates a'.pos _ _ (hk j i k)).1,
    sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun k _ =>
    (rates a'.pos _ _ (hk j i k)).2⟩

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms width_psi
#print axioms rates
#print axioms spaced
#print axioms old_rates
#print axioms new_rates
