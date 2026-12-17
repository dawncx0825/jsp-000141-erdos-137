import OAI.NumberTheory.Beal.NeutralSubstitution.Coercive

/- The overlapping-band argument follows OpenAI math d8a83e95,
   Beal/NeutralSubstitution/Coercive.lean, Apache-2.0. Here the row
   constraints can involve several different pole directions.
   Only a two-sided bound on the height of the chosen row is needed. -/
namespace Erdos137.Up
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (rowHeight logBand logBand_lo logBand_hi Row)
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] (L : Band → Row K → Prop)

def spansAt (D : Band) := ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, L D (b i)

theorem row_independent {D : Band} {x y : Row K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hl : L D x) (hr : L D y)
    (h : rowHeight x ≠ rowHeight y) : spansAt L D := by
  have hi : LinearIndependent K ![x,y] := by
    rw [LinearIndependent.pair_iff' hx]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy (zero_smul ..)
    exact h (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp [Row]), fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hl
  · exact hr

theorem many_bases {g : ℝ} (hg : 0 < g)
    (restrict : ∀ {D D' : Band} {x}, D' ≤ D → L D x → L D' x)
    {a b c : ℝ} (ha : 0 < a)
    (one : ∀ᶠ t in atTop, ∃ x : Row K, x ≠ 0 ∧ L (logBand (add_pos hg hg) t) x ∧
      a*exp t-c ≤ rowHeight x ∧ rowHeight x ≤ b*exp t) :
    ∃ N : ℕ, ∀ᶠ t in atTop, ∃ i : Fin N, spansAt L (logBand hg (t+i.val*g+g)) := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, b+|c| < exp (N*g)*a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop _)).exists
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 one
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop 0] with t ht ht'
  let u (n : ℕ) := t+n*g
  choose x hx hl hlow hhigh using
    fun n => h₀ (u n) (ht.trans (le_add_of_nonneg_right (by positivity)))
  by_contra! hbad
  have heq (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (by omega)).trans
      by_contra hne
      apply hbad ⟨n,hn⟩
      apply row_independent L (hx n) (hx (n+1)) (restrict _ (hl n)) (restrict _ (hl (n+1))) hne
      all_goals
        simp only [Band.le_iff,logBand_lo,logBand_hi,← exp_add,exp_le_exp,u,
          Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        constructor <;> linarith
  have he := hlow N
  rw [← heq N le_rfl] at he
  have hup := hhigh 0
  simp only [u,Nat.cast_zero,zero_mul,add_zero] at hup
  have h' := mul_lt_mul_of_pos_left hN (exp_pos t)
  have hc : c ≤ exp t*|c| :=
    (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht'))
  simp only [u,exp_add] at he
  nlinarith

end
end Erdos137.Up
#print axioms Erdos137.Up.row_independent
#print axioms Erdos137.Up.many_bases
