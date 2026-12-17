import ScalarFrameFeeList

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e δ w W L B ω : ℝ} {n d : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

def complexity (W : ℝ) :=
  worst (fun q => (gateCount (F.D q):ℝ) * levelTop (H q) (d+T.card) *
    (Nat.card Z : ℝ) * (2 * ((F.D q).width F.b (fun _ => W) F.ℓ) + 48))

omit [Fintype ι] [NumberField K] in
theorem circuit_bound (W : ℝ) :
    circuitFee F W ≤ n * (Fintype.card Q:ℝ) * (complexity F W * exp (-F.ℓ/4)) := by
  calc
    _ ≤ ∑ _q : Q, (n:ℝ) * (complexity F W * exp (-F.ℓ/4)) := by
      refine sum_le_sum fun q _ => ?_
      have h := le_worst (fun r => (gateCount (F.D r):ℝ) * levelTop (H r) (d+T.card) *
        (Nat.card Z : ℝ) * (2 * ((F.D r).width F.b (fun _ => W) F.ℓ) + 48)) q
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (Nat.cast_nonneg _))
      rw [rate,Nat.card_prod,Nat.card_fin,Nat.cast_mul]
      ring
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

/-- Per output coordinate. The packet count is absent. L measures the
number of old and new markers in units of the output-sector mass. -/
def quote (B W L ω t δ : ℝ) (k : ℕ) :=
  k * (complexity F W * exp (-F.ℓ/4) / ω + δ * L * multiplier F B W)
    + L * (3*δ*t)

set_option maxHeartbeats 900000 in
theorem scaled (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hw : 0 ≤ w) (hω : 0 < ω)
    (hu : w + increase ds F.b ≤ W)
    (hl : accumulated u load + freshMass ds S ≤ L * (n * (Fintype.card Q:ℝ) * ω))
    (hold : ∀ a ∈ ds, ∀ i, a.κ ≤ δ * (u.bands i).lo)
    (ho : ordered ds δ) (hb : ∀ a ∈ ds, log a.v.resPrime.val ≤ B)
    (hh : ∀ a ∈ ds, FitsPeriod a.s a.tiles δ) :
    mixedBudget F S w (accumulated u density) (accumulated u correction) ds ≤
      quote F B W L ω t δ ds.length * (n * (Fintype.card Q:ℝ) * ω) := by
  have hmass := (le_add_of_nonneg_left (previous_nonneg u)).trans hl
  refine (budget_le u ds F ht hδ hw hu hl hold ho hb hh).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (circuit_bound F W) le_rfl)
    (Nat.cast_nonneg ds.length)) (mul_le_mul_of_nonneg_right hmass
      (show 0 ≤ 3*δ*t by positivity))).trans_eq ?_
  unfold quote
  field_simp

def constant (B W L ω t : ℝ) (k : ℕ) :=
  k * (complexity F W / ω + L * multiplier F B W) + L * (3*t)

omit [Fintype ι] in
theorem quote_le {G : ℕ} (hω : 0 < ω)
    (hg : 4*(log G)^2 ≤ F.ℓ) (k : ℕ) :
    quote F B W L ω t (eps G) k ≤ eps G * constant F B W L ω t k := by
  have he : exp (-F.ℓ/4) ≤ eps G :=
    Real.exp_le_exp.mpr (by linarith only [hg])
  have hc : 0 ≤ complexity F W := worst_nonneg _
  unfold quote constant
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hc) hω.le) le_rfl)
      (Nat.cast_nonneg k)) le_rfl).trans_eq ?_
  ring

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms circuit_bound
#print axioms scaled
#print axioms quote_le
