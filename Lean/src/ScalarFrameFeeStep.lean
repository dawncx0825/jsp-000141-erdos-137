import ScalarFrameFeeTiles
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e δ w W L B : ℝ} {n d : ℕ} {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

def mixedEstimate (S : ι → Sector) (w D C : ℝ) :=
  circuitFee F w + D * (a.κ * log a.v.resPrime.val) +
  a.κ * ((C + D * (w + archLoss F.b + log 2 / 2)) / a.v.place.weight) +
    spill (S:=S) a

def mixedBudget (S : ι → Sector) : ℝ → ℝ → ℝ → List (Pass K ι p t) → ℝ
  | _, _, _, [] => 0
  | W, D, C, a::as => mixedEstimate a F S W D C +
      mixedBudget S (W + growth F.b a) (D + additional a S density)
        (C + additional a S correction) as

theorem budget_eq_mixed {q : Q → P → Fin n → ι} (w D C : ℝ) (ds : List (Pass K ι q t)) :
    budget F S w D C ds = mixedBudget F S w D C ds := by
  induction ds generalizing w D C with
  | nil => rw [budget,mixedBudget]
  | cons a ds ih => rw [budget,mixedBudget,ih]; rfl

omit [Fintype ι] in
theorem circuit_mono (hw : w ≤ W) :
    circuitFee F w ≤ circuitFee F W := by
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hh := Runtime.level_nonneg (F.pos q) (d+T.card)
  have hr := width_bound F.b (Y:=fun _ => w) (F.D q) (fun _ => hw) F.ℓ
  unfold rate
  gcongr

def multiplier (B W : ℝ) :=
  B + (2 + (W + archLoss F.b + log 2 / 2)) * (Module.finrank ℚ K : ℝ)

theorem previous_le (hL : accumulated u load ≤ L) (hw : w ≤ W) (hw₀ : 0 ≤ w)
    (hδ : 0 ≤ δ) (hk : ∀ i, a.κ ≤ δ * (u.bands i).lo)
    (hb : log a.v.resPrime.val ≤ B) :
    accumulated u density * (a.κ * log a.v.resPrime.val) +
      a.κ * ((accumulated u correction + accumulated u density *
        (w + archLoss F.b + log 2 / 2)) / a.v.place.weight) ≤
    δ * L * multiplier F B W := by
  obtain ⟨hd,hc⟩ := old_rates u a hk
  have hpos := (previous_nonneg u).trans hL
  have hm := mul_le_mul_of_nonneg_left hL hδ
  have hv := hd.trans hm
  have hx : a.κ * (accumulated u correction + accumulated u density *
      (w + archLoss F.b + log 2 / 2)) ≤
      δ * L * (2 + (W + archLoss F.b + log 2 / 2)) := by
    rw [mul_add,← mul_assoc,mul_add (δ*L),mul_comm (δ*L) 2]
    have hr := add_nonneg (add_nonneg hw₀ (archLoss_nonneg F.b))
      (div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 2))
    exact add_le_add (hc.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
      (mul_le_mul hv (by linarith only [hw]) hr (mul_nonneg hδ hpos))
  have hv' : a.v.place.weight⁻¹ ≤ (Module.finrank ℚ K : ℝ) := by
    simpa using one_div_le_one_div_of_le
      (inv_pos.mpr (show 0 < (Module.finrank ℚ K : ℝ) by exact_mod_cast Module.finrank_pos))
      a.v.place.inv_finrank_le_weight
  rw [multiplier,mul_add (δ * L),← mul_assoc (δ * L) (2+_),← mul_div_assoc,
    div_eq_mul_inv,mul_left_comm,← mul_assoc]
  refine add_le_add (mul_le_mul hv hb (log_prime_pos _).le (mul_nonneg hδ hpos)) ?_
  have hw' := hw₀.trans hw
  have h₀ := archLoss_nonneg F.b
  exact mul_le_mul hx hv' (inv_nonneg.mpr a.v.place.weight_pos.le) (by positivity)

theorem estimate_le (hL : accumulated u load ≤ L) (hw : w ≤ W) (hw₀ : 0 ≤ w)
    (hδ : 0 ≤ δ) (hk : ∀ i, a.κ ≤ δ * (u.bands i).lo)
    (hb : log a.v.resPrime.val ≤ B) (ht : 0 ≤ t) (htile : FitsPeriod a.s a.tiles δ) :
    mixedEstimate a F S w (accumulated u density) (accumulated u correction) ≤
      circuitFee F W + δ * L * multiplier F B W + additional a S load * (3*δ*t) := by
  unfold mixedEstimate
  rw [add_assoc (circuitFee F w)]
  exact add_le_add (add_le_add (circuit_mono F hw)
    (previous_le u a F hL hw hw₀ hδ hk hb)) (spill_le a ht htile)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms circuit_mono
#print axioms previous_le
#print axioms estimate_le
