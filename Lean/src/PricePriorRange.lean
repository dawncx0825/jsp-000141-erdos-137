import PricePriorFull
import PricePriorBasal
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open SectorTap
variable {E X L J : Type} [Field E] [Finite X] [Nonempty X] [Fintype L] [Fintype J]
  (b : Module.Basis J ℤ (𝓞 E)) (f : X → L → 𝓞 E) {w : ℝ}

theorem raw_range (hw : 0 ≤ w) (h : ∀ x l, Within b w (f x l)) :
    log (Set.range f).ncard ≤ Fintype.card L * (Fintype.card J * (log 3 + w)) := by
  let c (z : L → 𝓞 E) (i : L × J) := b.equivFun (z i.1) i.2
  have hc : Function.Injective c := by
    intro z z' he
    exact funext fun l => b.equivFun.injective (funext fun j => congrFun he (l,j))
  refine (log_range_le f c hc (fun _ => -exp w) (fun _ => exp w)
    (fun x i => abs_le.mp (h x i.1 i.2))).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ]
  gcongr
  rw [← log_exp w,← log_mul (by norm_num) (exp_pos _).ne',log_exp]
  exact log_le_log (by linarith [exp_pos w]) (by linarith [one_le_exp_iff.mpr hw])

variable [NumberField E] {I : Type} [Fintype I] {N Z G : ℕ} (S : Signals I E N Z G)
  {H C D : ℝ} {P : Sector}

set_option maxHeartbeats 800000 in
omit [Fintype I] in
theorem raw_normalized (hg : 1 ≤ (G:ℝ)) (hw : 0 ≤ w) (hD : w ≤ D * (G:ℝ)^100)
    (hC : (Fintype.card L:ℝ) ≤ Fintype.card S.J * (batch G:ℝ) * C)
    (hH : 0 ≤ H) (hh : H ≤ 2 * (G:ℝ)^6)
    (hp : P.mass = S.ω₀) (h : ∀ x l, Within b w (f x l)) :
    rawSize P f H ≤ S.scale * ((2*C*Fintype.card J*(log 3 + D)) * (G:ℝ)^106) := by
  have hl := raw_range b f hw h
  have h₀ : 0 ≤ log (3:ℝ) := log_nonneg (by norm_num)
  have hw' : log 3 + w ≤ (log 3 + D) * (G:ℝ)^100 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right h₀ (one_le_pow₀ hg)) hD
  have hr := mul_le_mul hC (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (Fintype.card J)))
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h₀ hw)) ((Nat.cast_nonneg _).trans hC)
  have hs := S.pos
  rw [rawSize,hp]
  refine (mul_le_mul_of_nonneg_left (hl.trans hr) (mul_nonneg hs.le hH)).trans ?_
  have hn : 0 ≤ log ((Set.range f).ncard:ℝ) := log_nonneg (by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le)
    (hn.trans (hl.trans hr))).trans_eq ?_
  rw [Signals.scale]
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.raw_range
#print axioms Erdos137.Price.raw_normalized
