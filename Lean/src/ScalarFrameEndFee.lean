import ScalarFrameEndPage
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

open Erdos137.Up.Calendar
open Real (log exp)
variable [Fintype ι] (u : Tape K ι S t) {P' Q' : Type} {b G : ℕ} {p' : Q' → P' → Fin b → ι}
    (ds : List (Pass K ι p' t)) [Fintype Q]
    (F : Factory K (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) Q n e H weight I d T J)

set_option maxHeartbeats 800000 in
theorem allowance_physical {m a : ℕ} (p : Q → P → Fin n → ι)
    (hc : ClockOK G m a) (hp : Physical u ds F G ((G:ℝ)^m)) :
    (play u ds).allowance F p ≤
      1/(G:ℝ)^a * (n * (Fintype.card Q:ℝ) * angular G) := by
  obtain ⟨hg,_,hr,ht,hρ⟩ := hc
  let R := ((G:ℝ)^m)^3
  have hl := physical_limits u ds F (by linarith) hr ht hp
  have hs : size F.b (play u ds) ≤ R := (play_size u ds F.b).trans hl.size
  have he : exp (-F.ℓ/4) ≤ eps G * angular G := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (eps_pos G) (angular_pos G)),
      Real.log_mul (eps_pos G).ne' (angular_pos G).ne',eps,Real.log_exp,Real.log_exp]
    linarith only [hl.slack]
  have h₀ : 1 ≤ R := le_trans (by norm_num) hl.floor
  have h₁ : complexity F R ≤ R^8 :=
    (complexity_le F hl.floor hl.circuit).trans (pow_le_pow_right₀ h₀ (by decide))
  have h₂ : complexity F R * exp (-F.ℓ/4) ≤ 1/(G:ℝ)^a * angular G := by
    refine (mul_le_mul h₁ he (Real.exp_pos _).le (by positivity)).trans ?_
    rw [← mul_assoc,mul_comm _ (eps G)]
    exact mul_le_mul_of_nonneg_right hρ (angular_pos G).le
  exact (allowance_le (play u ds) F p hs).trans ((circuit_bound F R).trans
    ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ n * (Fintype.card Q:ℝ))).trans_eq
      (by ring)))

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms allowance_physical
