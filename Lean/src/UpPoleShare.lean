import UpMixedBoxes
import UpMarkStable
namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row)
open scoped Classical
noncomputable section
variable {G E : Type} [Fintype G] [Field E] [NumberField E]
    (T : Finset (FinPlace E)) (n : FinPlace E → ℕ) (b : FinPlace E → G) (p : G → E)

def polePortion (g : G) := weighted (T.filter (fun v => b v = g)) (poleLog n)

theorem polePortion_sum : (∑ g, polePortion T n b g) = weighted T (poleLog n) := by
  unfold polePortion weighted
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem pole_filter (x : Row E) :
    weighted T (poleLine (p ∘ b) n x) =
      ∑ g with x 0 * p g = x 1, polePortion T n b g := by
  unfold polePortion weighted poleLine
  conv_rhs => enter [2,g]; rw [sum_filter]
  rw [sum_comm (s := univ.filter (fun g => x 0 * p g = x 1))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_filter, sum_eq_single (b v)]
  · simp [mul_ite]
  · intro g _ hg
    simp [Ne.symm hg]
  · simp

theorem polePortion_cap (x : Row E) {A : ℝ} (ha : 0 ≤ A)
    (hp : ∀ g, polePortion T n b g ≤ A)
    (hh : 2 * (univ.filter (fun g => x 0 * p g = x 1)).card ≤ Fintype.card G) :
    weighted T (poleLine (p ∘ b) n x) ≤ Fintype.card G * A / 2 := by
  rw [pole_filter]
  refine le_trans (sum_le_sum fun g _ => hp g) ?_
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have hc : (2:ℝ) * ((univ.filter (fun g => x 0 * p g = x 1)).card:ℝ) ≤
    (Fintype.card G:ℝ) := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_right hc ha]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Algebra F E] [Algebra K E] [IsScalarTower F K E] [IsGalois F E]

def poleMark (φ : Gal(E/ℚ)) (q : K) (g : Gal(E/F)) := φ (g.symm (algebraMap K E q))

include h in
theorem pole_half (φ : Gal(E/ℚ)) (x : Row E) (hx : x ≠ 0) :
    2 * (univ.filter (fun g : Gal(E/F) => x 0 * poleMark φ q g = x 1)).card ≤
      Fintype.card Gal(E/F) := by
  have hn : φ.symm (x 0) ≠ 0 ∨ φ.symm (x 1) ≠ 0 := by
    by_contra! he
    have hh : x 0 = 0 ∧ x 1 = 0 := by simpa using he
    apply hx
    funext k
    fin_cases k
    · exact hh.1
    · exact hh.2
  have hk := h.mark_half _ _ hn
  have he : ∀ g : Gal(E/F), x 0 * poleMark φ q g = x 1 ↔
      φ.symm (x 0) * g.symm (algebraMap K E q) = φ.symm (x 1) := by
    intro g
    conv_lhs => rw [← φ.symm.injective.eq_iff]
    simp [poleMark]
  simp_rw [he]
  exact hk

end
end Erdos137.Up
#print axioms Erdos137.Up.polePortion_cap
#print axioms Erdos137.Up.pole_half
