import UpChebSweepChoose
namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

open Reverse
theorem invCap_mono (K : Type) [Field K] [NumberField K] {m n : ℕ}
    {B : ℝ} (hB : 1 ≤ B) (hm : m ≤ n) : invCap K m B ≤ invCap K n B := by
  have hb := zero_le_one.trans hB
  simp only [invCap,ceilingDet,Fintype.card_perm,Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul
    (Nat.cast_le.mpr (Nat.factorial_le hm)) (pow_le_pow_right₀ hB hm)
    (by positivity) (by positivity)) _

variable {α β : Type} (C : Menu K α β σ G (n+n)) (k : Λ → ℕ)
    {B H top cap : ℝ} (s : SweepScale C k B top cap)
    (x : State K σ G (n+n)) [Fintype σ]

/-- Common scales need only allow one more power of the period prime.
This is independent of the size and ordering of the prefix family. -/
theorem wide (hx : Valid B H p.val x) (hH : 0 ≤ H)
    (ρ : σ × Fin n → FinPlace K)
    (hr : noise s.v ρ C.N ≤ s.noise) (j : Λ) :
    Wide p x C s.v ρ (k j) := by
  let θ := fun i : Fin n => Fin.natAdd n i
  have hm := factor_legal p x hx s.hB hH
  refine tensor_lower (factors p x) (scales p θ C x.history)
    (fun q => (hm q).unit) s.hB (fun q => (hm q).small)
    (scales_pos p θ C _) C.r C.pos s.D (fun q => (s.pos q).le) ?_ ?_
  · intro τ q i
    have hq := width_le (n:=n) p q
    have hB := zero_le_one.trans s.hB
    have hp := (s.pos q).le
    refine le_trans ?_ (C.wide x.history s.D s.wide τ q (liftAt p θ q i))
    apply mul_le_mul (invCap_mono K s.hB hq)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hp) (by positivity)
    unfold invCap ceilingDet
    positivity
  intro τ
  exact (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans (s.room j τ)

theorem wide_cap (hx : Valid B H p.val x) (hH : 0 ≤ H)
    (ρ : σ × Fin n → FinPlace K)
    (hr : noise s.v ρ C.N ≤ noiseCap s.v C.N)
    (hcap : noiseCap s.v C.N ≤ s.noise) (j : Λ) :
    Wide p x C s.v ρ (k j) := wide p C k s x hx hH ρ (hr.trans hcap) j

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.wide_cap
