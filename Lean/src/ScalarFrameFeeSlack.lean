import ScalarFrameFeeObserved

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

/- The angular mass can be smaller than every inverse polynomial.
Cancel it against the exponential shadow error before dropping the slack. -/
omit [Fintype ι] in
theorem absorbed (hω : 0 < ω) (hg : 4*((log G)^2 - log ω) ≤ F.ℓ) (k : ℕ) :
    quote F B W L ω t (eps G) k ≤ eps G * constant F B W L 1 t k := by
  have he : exp (-F.ℓ/4) ≤ eps G * ω := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (eps_pos G) hω),
      Real.log_mul (eps_pos G).ne' hω.ne',eps,Real.log_exp,Real.log_exp]
    linarith only [hg]
  have hh : complexity F W * exp (-F.ℓ/4) / ω ≤ complexity F W * eps G := by
    rw [div_le_iff₀ hω,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (worst_nonneg _)
  unfold quote constant
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl)
    (Nat.cast_nonneg k)) le_rfl).trans_eq ?_
  ring

theorem slack_bound (ht : 0 ≤ t) (hω : 0 < ω)
    (hw : Windows u ds G) (hg : 4*((log G)^2 - log ω) ≤ F.ℓ)
    (hW : size F.b u + increase ds F.b ≤ W)
    (hL : accumulated u load + freshMass ds S ≤ L * (n * (Fintype.card Q:ℝ) * ω))
    (hB : ∀ a ∈ ds, log a.v.resPrime.val ≤ B) :
    mixedBudget F S (size F.b u) (accumulated u density) (accumulated u correction) ds ≤
      eps G * constant F B W L 1 t ds.length * (n * (Fintype.card Q:ℝ) * ω) :=
  (scaled u ds F ht (eps_pos G).le (size_nonneg F.b u) hω hW hL hw.old hw.steps
    hB hw.period).trans (mul_le_mul_of_nonneg_right (absorbed F hω hg _) (by positivity))

omit [Fintype ι] [Fintype Q] [NumberField K] in
theorem width_split (b : Module.Basis Z ℤ (𝓞 K)) (C : Circuit K P n e weight I d T J)
    (W ℓ : ℝ) :
    C.width b (fun _ => W) ℓ = T.card * W + C.width b (fun _ => 0) ℓ := by
  induction C with
  | leaf l _ _ M =>
    change W + initial b M = _ + (0 + initial b M)
    simp
  | @gate d T U a he hd C D A ih ik =>
    change C.width b (fun _ => W) ℓ + D.width b (fun _ => W) ℓ +
      increment b A + ℓ + ℓ + ℓ =
      _ + (C.width b (fun _ => 0) ℓ + D.width b (fun _ => 0) ℓ +
        increment b A + ℓ + ℓ + ℓ)
    rw [card_union_of_disjoint hd,Nat.cast_add,ih,ik]
    ring

/-- Common polynomial bounds on the unexpanded circuits. -/
structure CircuitBounds (R : ℝ) : Prop where
  field : (Module.finrank ℚ K : ℝ) ≤ R
  arch : archLoss F.b ≤ R
  basis : (Nat.card Z:ℝ) ≤ R
  leaves : (T.card : ℝ) ≤ R
  top : ∀ q, levelTop (H q) (d + T.card) ≤ R
  zero : ∀ q, (F.D q).width F.b (fun _ => 0) F.ℓ ≤ R

omit [Fintype ι] in
theorem complexity_le (hR : 48 ≤ R) (hc : CircuitBounds F R) :
    complexity F R ≤ R^6 := by
  have hr : 0 ≤ R := by linarith
  unfold complexity worst
  refine csSup_le ⟨0,Set.mem_insert ..⟩ ?_
  rintro z (rfl|⟨q,rfl⟩)
  · positivity
  have hg : (gateCount (F.D q) : ℝ) ≤ R := by
    have he := gateCount_card (F.D q)
    exact (Nat.cast_le.mpr (by omega : gateCount (F.D q) ≤ T.card)).trans hc.leaves
  have hw : 2*(F.D q).width F.b (fun _ => R) F.ℓ + 48 ≤ R^3 := by
    rw [width_split]
    have h₀ := mul_le_mul_of_nonneg_right hc.leaves hr
    nlinarith only [hc.zero q,hR,h₀,mul_le_mul_of_nonneg_right hR (_root_.sq_nonneg R),
      mul_le_mul_of_nonneg_right hR hr]
  have hh := Runtime.level_nonneg (F.pos q) (d+T.card)
  have hw' := (F.D q).width_nonneg F.b (fun _ => hr) F.slack
  exact (mul_le_mul (mul_le_mul (mul_le_mul hg (hc.top q) hh hr)
    hc.basis (Nat.cast_nonneg _) (by positivity)) hw (by positivity)
    (by positivity)).trans_eq (by ring)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms absorbed
#print axioms slack_bound
#print axioms width_split
#print axioms complexity_le
