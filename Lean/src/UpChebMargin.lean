import UpChebMarked
import UpTapBranchLow
import UpChebExecution
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E I J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  {X Y G n M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  (S : Signals J E X Y G)


open Real Calendar Erdos137.Scalar.Frame.Cold

theorem exponent_bound (X Y : ℕ) :
    ∃ b : ℕ, ∀ l : Parts X Y, ∀ m : ℕ, portion l = 1/(2:ℝ)^m → m ≤ b := by
  let f (l : Parts X Y) := if h : ∃ a : ℕ, portion l = 1/(2:ℝ)^a then h.choose else 0
  refine ⟨univ.sup f, fun l m hm => ?_⟩
  have hf : f l = m := by
    have he : ∃ a : ℕ, portion l = 1/(2:ℝ)^a := ⟨m,hm⟩
    rw [show f l = he.choose by simp only [f,dite_eq_left he]]
    apply (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    simpa using he.choose_spec.symm.trans hm
  exact hf ▸ (le_sup (f:=f) (mem_univ l))

def slack (G b : ℕ) := 1 - exp (-eps G / ((b:ℝ)+1))

theorem slack_pos (G b : ℕ) : 0 < slack G b :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (eps_pos G)) (by positivity)))

theorem slack_fit (b m : ℕ) (h : m ≤ b) : (pad G).z ≤ (1 - slack G b)^m := by
  change exp (-eps G) ≤ _
  rw [slack,sub_sub_cancel,← exp_nat_mul,exp_le_exp,← mul_div_assoc,le_div_iff₀ (by positivity),
    mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonpos_left
    ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one))
    (neg_nonpos.mpr (eps_pos G).le)

theorem high_of_cap (d : Z → ℝ) (b : ℕ)
    (hb : ∀ l : Parts X Y, ∀ m : ℕ, portion l = 1/(2:ℝ)^m → m ≤ b)
    (hd : ∀ k, 0 ≤ d k) (hc : ∀ k, (3:ℝ)^b*d k ≤ S.H) :
    high S d (slack G b) := by
  refine ⟨sub_lt_self _ (exp_pos _),fun l m hm =>
    ⟨slack_fit b m (hb l m hm),fun k => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (hb l m hm)) (hd k)).trans (hc k)

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.exponent_bound
#print axioms Erdos137.Taps.Panel.slack_pos
#print axioms Erdos137.Taps.Panel.high_of_cap
