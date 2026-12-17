import ScalarFrameFeeSlack

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e δ w W L B ω R : ℝ} {n d G : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

def markerCount := Fintype.card u.U + (ds.map fun a => ∑ j, ∑ i, a.tiles.n j i).sum

theorem mass_count (hs : ∀ j, (S j).mass = ω) :
    accumulated u load + freshMass ds S = markerCount u ds * ω := by
  have h : freshMass ds S = ((ds.map fun a => ∑ j, ∑ i, a.tiles.n j i).sum:ℕ) * ω := by
    induction ds with
    | nil => simp [freshMass]
    | cons a ds ih =>
      rw [show freshMass (a::ds) S = additional a S load + freshMass ds S by simp [freshMass],ih]
      simp only [additional,load,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Nat.cast_sum,Finset.sum_mul]
  rw [h,markerCount,Nat.cast_add,add_mul]
  simp only [accumulated,load,hs,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype ι] in
theorem multiplier_le (hR : 48 ≤ R) (hc : CircuitBounds F R) :
    multiplier F R R ≤ R^3 := by
  have hr : 0 ≤ R := by linarith
  have h₂ : 2+(R+archLoss F.b+log 2/2) ≤ 3+2*R := by
    linarith only [hc.arch, Real.log_two_lt_d9]
  unfold multiplier
  refine (add_le_add le_rfl (mul_le_mul h₂ hc.field (Nat.cast_nonneg _) (by positivity))).trans ?_
  nlinarith only [hR,mul_le_mul_of_nonneg_right hR hr,
    mul_le_mul_of_nonneg_right hR (_root_.sq_nonneg R)]

omit [Fintype ι] in
theorem constant_le (hR : 48 ≤ R) (hc : CircuitBounds F R)
    (ht : t ≤ R) {k : ℕ} (hk : (k:ℝ) ≤ R) :
    constant F R R R 1 t k ≤ R^8 := by
  have hr : 0 ≤ R := by linarith
  unfold constant
  rw [div_one]
  refine (add_le_add (mul_le_mul hk (add_le_add (complexity_le F hR hc)
    (mul_le_mul_of_nonneg_left (multiplier_le F hR hc) hr)) ?_ hr)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)) hr)).trans ?_
  · have h₁ : 0 ≤ multiplier F R R := by
      have := archLoss_nonneg F.b
      have h₂ : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
      unfold multiplier
      positivity
    exact add_nonneg (worst_nonneg _) (mul_nonneg hr h₁)
  · have h₁ : 1 ≤ R := by linarith
    have h₂ : R^5 ≤ R^7 := pow_le_pow_right₀ h₁ (by decide)
    have h₃ : R^2 ≤ R^7 := pow_le_pow_right₀ h₁ (by decide)
    nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_right hR (pow_nonneg hr 7),pow_nonneg hr 7]

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms mass_count
#print axioms multiplier_le
#print axioms constant_le
