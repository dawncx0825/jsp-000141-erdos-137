import UpFinalBridgeGrid
namespace Erdos137.FinalPlanSheet
open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Taps Erdos137.Taps.Panel
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalClose Erdos137.FinalStage
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Type} [Field E] [NumberField E]

theorem reserve_limit (T : Finset (FinPlace E)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ G : ℕ in atTop,
      2 * ((1:ℕ):ℝ) * ((∑ v ∈ T, v.place.weight) * (G:ℝ)) / ((G ^ 2 + 1 : ℕ) : ℝ) +
        ξ / 2 ≤ ξ := by
  let L : ℝ := ∑ v ∈ T, v.place.weight
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * L / ξ))] with G hg
  change 4 * L / ξ ≤ (G:ℝ) at hg
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hξ).mp hg) (Nat.cast_nonneg (α:=ℝ) G)
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  push_cast
  unfold L at h
  linarith only [h,hξ]

theorem period_limit : ∀ᶠ G : ℕ in atTop, ((G^2:ℕ):ℝ) ≤ (G:ℝ)^38 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with G hG
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast hG) (by decide)

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  [IsGalois ℚ E] [IsTotallyComplex E]
  {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Z (V j) (fee j)}
  (A : Arrangement hζ V U fee D)

/-- All of these bounds must hold for the same grid and for every rounded
discount D₀ above the selected lower threshold. -/
structure Control (T : Finset (FinPlace E)) (l n G : ℕ) (D_min R ξ ε' err tolerance : ℝ) : Prop where
  count : Fintype.card ((↥A.m.s ⊕ Unit) × Parts X Z) ≤ G
  reserve : 2 * ((1:ℕ):ℝ) * ((∑ v ∈ T, v.place.weight) * (G:ℝ)) /
      ((G ^ 2 + 1 : ℕ) : ℝ) + ξ / 2 ≤ ξ
  pref : ∀ j : Fin (G^2 + 1), log (Carry.prefixPower T 0 l j.val) ≤ 1 * (G:ℝ)^40
  step : ∀ j : Fin (G^2 + 1), Carry.prefixPower T 0 l j.val * (Carry.support T)^l ∣
    Carry.prefixPower T 0 l (j.val + 1)
  units : ∀ j : Fin (G^2 + 1), ∀ v : FinPlace E, v ∉ T → v.abv (Carry.prefixPower T 0 l j.val) = 1
  shift : (n+n:ℕ) * R * (Module.finrank ℚ E * ((G:ℝ)^(-1:ℤ))) ≤ tolerance
  cold : ∀ x ≥ D_min, 2 * (2*tolerance + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
    massError E (exp (-x)) R n ≤ ε'
  pure : 2 * (2*tolerance + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err

omit [IsTotallyComplex E] in
theorem control_limit (T : Finset (FinPlace E)) (hT : Carry.Closed T)
    (l n : ℕ) (R : ℝ) {ξ ε' err : ℝ} (hξ : 0 < ξ) (hε : 0 < ε') (herr : 0 < err) :
    ∃ D_min tolerance : ℝ, 0 < tolerance ∧
      ∀ᶠ G : ℕ in atTop, Control A T l n G D_min R ξ ε' err tolerance := by
  obtain ⟨D_min,hD⟩ := eventually_atTop.1 (D5.mass_small E R n (half_pos hε))
  let η := min (ε'/4) (err/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨D_min,η/4,by positivity,?_⟩
  have hτ : ∀ᶠ G : ℕ in atTop, ((G^2:ℕ):ℝ) ≤ 1 * (G:ℝ)^38 := by simpa using period_limit
  let B := ((n+n:ℕ):ℝ) * R * Module.finrank ℚ E
  filter_upwards [eventually_ge_atTop (Fintype.card ((↥A.m.s ⊕ Unit) × Parts X Z)),
    reserve_limit T hξ, prefixPower_log_eventually T l 0 (τ_fn := fun G => G^2) 1 hτ,
    eventually_edge_transfer_le (A:=A) hη, eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B / (η/4)))]
    with G hc hr hp he hg hb
  refine ⟨hc,hr,prefixPower_log_le T hp,
    fun j => prefixPower_shift_dvd (T₀:=T) (T:=T) rfl (by simp) 0 j.val,
    fun j => prefixPower_units hT rfl 0 l j.val,?_,?_,?_⟩
  · have hG : (0:ℝ) < G := by exact_mod_cast hg
    change B / (η/4) ≤ (G:ℝ) at hb
    rw [zpow_neg_one,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hG]
    exact ((div_le_iff₀ (by positivity : 0 < η/4)).mp hb).trans_eq (mul_comm _ _)
  · intro x hx
    linarith only [hD x hx,he,show η ≤ ε'/4 from min_le_left ..]
  · linarith only [he,show η ≤ err/2 from min_le_right ..]
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.control_limit
