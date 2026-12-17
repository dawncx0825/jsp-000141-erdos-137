import PricePriorEdgeRate
import PricePriorTrimGain
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open scoped Topology
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
local notation "S" => loaded B F Y hY
variable (P : WindowPrice.System E) (R : Test E (loaded B F Y hY).env)
open Erdos137.Scalar.Frame.Cold.Prior
variable {ι : Type} [Fintype ι] (a : ι → Track E B.env) (s : Finset ι)

def priorSmall (v : FinPlace E) (C : ℝ) (G : ℕ) :=
  eps G * priorError hζ v V fee D +
    (C * ((G:ℝ)^80)⁻¹ + edgeCount hζ V U fee D A * (4 * (eps G * (G:ℝ)^110)))

omit [IsTotallyComplex E] in
theorem priorSmall_limit (v : FinPlace E) (C : ℝ) :
    Tendsto (priorSmall hζ V U fee D A v C) atTop (𝓝 0) := by
  have ht : Tendsto (fun G : ℕ => ((G:ℝ)^80)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (80:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa only [zero_mul,mul_zero,add_zero] using!
    (eps_zero.mul_const (priorError hζ v V fee D)).add ((ht.const_mul C).add
      (((decay 110).const_mul 4).const_mul (edgeCount hζ V U fee D A)))

set_option maxHeartbeats 1100000 in
theorem prior_small (v : FinPlace E) (C b ε δ raw : ℝ)
    (hg : 0 < G) (hh : B.H = (G:ℝ)^300)
    (he : ε + δ + (F.work.join Y).err + (b + markerBudget hζ V fee D B - archivedCost a sᶜ) + raw
      ≤ B.scale * (C * (G:ℝ)^110)) :
    eps G * priorError hζ v V fee D +
      ((G:ℝ)^190)⁻¹ * (priorDebt B F Y hζ V U fee D A a s b ε δ + raw) / B.scale ≤
    priorSmall hζ V U fee D A v C G := by
  have hg' : 0 < (G:ℝ) := by positivity
  have h := edge_small B hζ V U fee D A (hh.symm ▸ (by positivity : 0 ≤ (G:ℝ)^300))
  rw [hh] at h
  have hu : priorDebt B F Y hζ V U fee D A a s b ε δ + raw ≤
      B.scale * (C * (G:ℝ)^110 + edgeCount hζ V U fee D A * (4 * eps G * (G:ℝ)^300)) := by
    unfold priorDebt
    rw [mul_add]
    linarith only [h,he]
  unfold priorSmall
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity)) B.scale_pos.le).trans_eq ?_)
  have hB := B.scale_pos
  field_simp

end
end Erdos137.Price
#print axioms Erdos137.Price.priorSmall_limit
#print axioms Erdos137.Price.prior_small
