import ScalarFrameFeeBand
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar Erdos137.PrimeSplit
open Real (log exp)
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q : Type} [Field K] [NumberField K] {S : ι → Sector}
  {t κ w δ : ℝ} {n G : ℕ} {p : Q → P → Fin n → ι}
  {v : FinPlace K} {ix : ι → Type} [∀ j, Fintype (ix j)]
  (s : ∀ j, Step v (ix j))

/-- Local condition checked from the nominal log lengths before padding. -/
def FitsPeriod (C : Tiles s κ t) (δ : ℝ) : Prop :=
  ∀ j i, ∑ k, (C.B j i k).len ≤ log v.resPrime.val + ((C.n j i : ℝ)*(3*δ))

variable (he : v.e = 1) (hf : v.f = 1)
theorem filler_fits (x : (j : ι) → ix j → ℝ)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (low : ∀ j i, t * (padded G (interval (x j i) w hw)).hi ≤ κ * log v.resPrime.val)
    (h : w ≤ log v.resPrime.val + (eps G)^2) :
    FitsPeriod s (filler s he hf x hw hl low) (eps G) := by
  intro j i
  have hε : eps G ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (filler_budget s he hf x hw hl low j i h).trans ?_
  change _ ≤ log v.resPrime.val + ((1:ℕ):ℝ)*(3*eps G)
  push_cast
  nlinarith [eps_pos G]

theorem completion_fits {m : (j : ι) → ix j → ℕ}
    (D : (j : ι) → (i : ix j) → Fin (m j i) → Band)
    (b : (j : ι) → (i : ix j) → Fin (m j i) → ℝ)
    (l : (j : ι) → ix j → ℝ)
    (phase : ∀ j i k, Hits (log v.resPrime.val) (eps G/10) (log (D j i k).lo - b j i k))
    (span : ∀ j i, ∀ x ∈ Set.Ico (l j i) (l j i + log v.resPrime.val),
      ∃ k, b j i k ≤ x ∧ x < b j i k + (D j i k).len)
    (low : ∀ j i k, t * (padded G (D j i k)).hi ≤ κ * log v.resPrime.val)
    (h : ∀ j i, ∑ k, (D j i k).len = log v.resPrime.val) :
    FitsPeriod s (completion s he hf D b l phase span low) (eps G) := by
  intro j i
  rw [completion_budget s he hf D b l phase span low j i (h j i)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [eps_pos G]) (Nat.cast_nonneg _))

variable [Fintype ι] (a : Pass K ι p t) (u : Tape K ι S t)

omit [Fintype ι] in
theorem previous_nonneg : 0 ≤ accumulated u load :=
  sum_nonneg fun i _ => (S (u.key i)).mass_pos.le

theorem fresh_nonneg : 0 ≤ additional a S load :=
  sum_nonneg fun j _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (S j).mass_pos.le

theorem spill_le (ht : 0 ≤ t) (hh : FitsPeriod a.s a.tiles δ) :
    spill (S:=S) a ≤ additional a S load * (3*δ*t) := by
  rw [additional,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hh' : gap a j i ≤ (a.tiles.n j i : ℝ)*(3*δ) := by
    unfold gap
    linarith only [hh j i]
  refine (mul_le_mul_of_nonneg_left hh' (mul_nonneg (S j).mass_pos.le ht)).trans_eq ?_
  simp only [load,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms filler_fits
#print axioms completion_fits
#print axioms spill_le
