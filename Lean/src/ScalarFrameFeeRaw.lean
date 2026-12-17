import ScalarFrameFeeSuffix

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section
variable {K ι P Q : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h ω R : ℝ} {n d G : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ys ds : List (Pass K ι p t))
    [Fintype Q] (F : Factory K (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) Q n e H weight I d T J)

/-- Geometry and arithmetic of a finite list. The angular width, depth and
padding are fixed here and do not appear among the budget assumptions. -/
structure Physical (G : ℕ) (R : ℝ) : Prop where
  basis : F.b = RingOfIntegers.basis K
  angles : ∀ j, (S j).mass = angular G
  slack : 32*(log G)^4 ≤ F.ℓ
  top : t = (G:ℝ)^300
  circuit : CircuitBounds F (R^3)
  conv : conversion K ≤ R
  steps : (ds.length:ℝ) ≤ R
  logp : ∀ a ∈ ds, log a.v.resPrime.val ≤ R
  start : ∀ j (z : u.X) (σ : K →+* ℂ), ‖σ (u.f j z)‖ ≤ exp R
  factors : ∀ a ∈ ds, ∀ j (σ : K →+* ℂ), ‖σ (a.s j).factor‖ ≤ exp R
  count : (markerCount u ds:ℝ) ≤ R * (n * (Fintype.card Q:ℝ))

theorem physical_limits (hg : 1 ≤ log G) (hR : 48 ≤ R) (ht : (G:ℝ)^300 ≤ R)
    (hp : Physical u ds F G R) :
    Limits u ds F G (angular G) (R^3) := by
  have hr : 0 ≤ R := by linarith
  have hc : R ≤ R^3 := le_self_pow₀ (by linarith) (by decide)
  refine ⟨hR.trans hc,hp.angles,(angular_slack hg).trans hp.slack,
    hp.top.le.trans (ht.trans hc),hp.circuit,hp.steps.trans hc,fun a ha => (hp.logp a ha).trans hc,
    ?_,hp.count.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  rw [hp.basis]
  refine (cumulative_size u ds hp.start hp.logp hp.factors).trans ?_
  rw [max_eq_right hr]
  have hx := mul_le_mul hp.steps (add_le_add hp.conv (le_refl R))
    (by
      have h₀ := (Carry.radius_control K).choose_spec.1.trans (conversion_le K)
      exact add_nonneg h₀ hr) hr
  nlinarith only [hp.conv,hx,mul_le_mul_of_nonneg_right hR (_root_.sq_nonneg R),
    mul_le_mul_of_nonneg_right hR hr,hr]

def ClockOK (G m a : ℕ) : Prop :=
  301 ≤ log G ∧ (log G)^2 ≤ (G:ℝ)/2 ∧
    48 ≤ (G:ℝ)^m ∧ (G:ℝ)^300 ≤ (G:ℝ)^m ∧
    eps G * (((G:ℝ)^m)^3)^8 ≤ 1/(G:ℝ)^a

theorem eventual_clock {m : ℕ} (hm : 300 ≤ m) (a : ℕ) :
    ∀ᶠ G : ℕ in atTop, ClockOK G m a := by
  filter_upwards [clock_large,price_threshold (m*3) a,eventually_ge_atTop (48:ℕ)]
    with G hg hp h48
  have hG : 48 ≤ (G:ℝ) := by exact_mod_cast h48
  have h₀ : 1 ≤ (G:ℝ) := by linarith
  rw [pow_mul] at hp
  exact ⟨hg.1,hg.2,hG.trans (le_self_pow₀ h₀ (by omega)),pow_le_pow_right₀ h₀ hm,hp⟩

theorem physical_cost {m a : ℕ} (hc : ClockOK G m a)
    (hw : Windows u (ys ++ ds) G) (hp : Physical u (ys ++ ds) F G ((G:ℝ)^m)) :
    mixedBudget F S (size F.b (play u ys)) (accumulated (play u ys) density)
      (accumulated (play u ys) correction) ds ≤
      1/(G:ℝ)^a * (n * (Fintype.card Q:ℝ) * angular G) := by
  obtain ⟨hg,_,hr,ht,hρ⟩ := hc
  exact suffix_cost u ys ds F hw
    (physical_limits u (ys++ds) F (by linarith) hr ht hp)
    (by rw [hp.top]; positivity) (angular_pos G) hρ

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms physical_limits
#print axioms eventual_clock
#print axioms physical_cost
