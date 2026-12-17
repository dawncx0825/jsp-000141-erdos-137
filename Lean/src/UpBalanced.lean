import UpFlagMargin
import UpPoleShare
namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box logBand)
open scoped Classical
noncomputable section
variable {G E : Type} [Fintype G] [Nonempty G] [Field E] [NumberField E]
    (T : Finset (FinPlace E)) (n : FinPlace E → ℕ) (b : FinPlace E → G) (p : G → E)

def balanced (P e : ℝ) := ∀ g, |(Fintype.card G:ℝ) * polePortion T n b g - P| ≤ e

theorem balance_estimate {P e : ℝ} (h : balanced T n b P e)
    (x : Row E)
    (hh : 2 * (univ.filter (fun g => x 0 * p g = x 1)).card ≤ Fintype.card G) :
    P - e ≤ weighted T (poleLog n) ∧ weighted T (poleLog n) ≤ P + e ∧
    weighted T (poleLine (p ∘ b) n x) ≤ (P + e) / 2 := by
  have hc : (0:ℝ) < Fintype.card G := by positivity
  have hu (g : G) : polePortion T n b g ≤ (P+e) / Fintype.card G := by
    rw [le_div_iff₀ hc]
    linarith [(abs_le.mp (h g)).2]
  have hl (g : G) : (P-e) / Fintype.card G ≤ polePortion T n b g := by
    rw [div_le_iff₀ hc]
    linarith [(abs_le.mp (h g)).1]
  have hn (g : G) : 0 ≤ polePortion T n b g :=
    sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le
      (mul_nonneg (Nat.cast_nonneg _) (NeutralSubstitution.prime_log_pos _).le)
  rw [← polePortion_sum T n b]
  obtain ⟨g⟩ := ‹Nonempty G›
  refine ⟨le_trans ?_ (sum_le_sum (s:=univ) fun j _ => hl j),
    le_trans (sum_le_sum (s:=univ) fun j _ => hu j) ?_,
    le_trans (polePortion_cap T n b p x ((hn g).trans (hu g)) hu hh) ?_⟩ <;>
    simp [nsmul_eq_mul, ← mul_div_assoc,mul_div_cancel_left₀ _ hc.ne']

end
end Erdos137.Up
#print axioms Erdos137.Up.balance_estimate
