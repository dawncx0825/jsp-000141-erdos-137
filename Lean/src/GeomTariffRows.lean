import GeomTariff

/- A positive saving on an arbitrary rank block can be converted into
   the nonnegative, constant discount used by WindowPrice.Test.
   A fixed finite factor in the signal size is harmless. -/
noncomputable section
namespace Erdos137.Relative.Joint.Rows
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Real
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {κ δ C z B : ℝ}

theorem choose_discount {Δ η s r : ℝ} (he : 0 < η) (hΔ : 2*η ≤ Δ)
    (hs : 0 < s) (hr : 1 ≤ r) (hr' : (1-r⁻¹)*Δ ≤ η) :
    0 ≤ (r*s)*(Δ-2*η) ∧ s*(-Δ+η) ≤ -((r*s)*(Δ-2*η)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hx : r*Δ - Δ ≤ r*η := by
    simpa only [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr0.ne', sub_mul, one_mul]
      using mul_le_mul_of_nonneg_left hr' hr0.le
  have h : -Δ+η ≤ -(r*(Δ-2*η)) := by nlinarith only [hx,mul_le_mul_of_nonneg_right hr he.le]
  exact ⟨mul_nonneg (mul_pos hr0 hs).le (sub_nonneg.mpr hΔ),
    (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by ring)⟩

theorem short_row {I : Type} [Fintype I] (σ : E →+* ℂ)
    (x χ : I → E) {s : ℝ} (hc : ∀ i, ‖σ (χ i)‖ ≤ exp (-s))
    (hx : ∑ i, ‖σ (x i)‖ ≤ C) :
    ‖σ (∑ i, χ i * x i)‖ ≤ exp (-s) * C := by
  rw [map_sum]
  refine (norm_sum_le ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hx (exp_pos _).le))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [map_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

theorem short_of_rows (Y : Rows E A) (I : Fin Y.count → Type)
    [∀ i, Fintype (I i)] (x : ∀ i, X → I i → E) (χ : ∀ i, I i → E)
    (hc : ∀ i (σ : E →+* ℂ) k, ‖σ (χ i k)‖ ≤ exp (-(Y.W i).tau))
    (hx : ∀ i (σ : E →+* ℂ) a, ∑ k, ‖σ (x i a k)‖ ≤ C)
    (h : ∀ i a, ((Y.W i).x a : E) / (Y.W i).d = ∑ k, χ i k * x i a k) :
    Y.Short C := by
  intro i σ a
  rw [h]
  exact short_row σ _ _ (hc i σ) (hx i σ a)

theorem pure_group (G : Joint.Plan E A) (h : G.rest.Pure) : G.test.Pure := by
  unfold Plan.test Test.Pure
  refine (Test.all_add ..).mpr ⟨h,?_⟩
  refine sum_induction _ (fun t : Test E A => t.Pure) (fun _ _ h₁ h₂ =>
    (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  intro i _
  unfold Batch.test
  simp [Test.Pure,Win.marker]

end Erdos137.Relative.Joint.Rows
#print axioms Erdos137.Relative.Joint.Rows.choose_discount
#print axioms Erdos137.Relative.Joint.Rows.short_of_rows
#print axioms Erdos137.Relative.Joint.Rows.pure_group
