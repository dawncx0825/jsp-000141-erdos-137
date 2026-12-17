import PriceSaturation
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α : Type} [Fintype α]
  {g f : Strip b} {s : Jets.Slot p K}

def sheet (s : Jets.Slot p K) (d : α → ℕ) (R : Matrix α α P.R) (g : Strip b) :=
  (univ.sup fun i => (T.jet I s (d i) g).pull (axis T i)).pull (matrixAct T R)

theorem sheet_le (d : α → ℕ) (R : Matrix α α P.R) (g : Strip b) :
    sheet T I s d R g ≤ wholeStrip T I α g :=
  (pull_mono _ (Finset.sup_mono_fun fun i _ => pull_mono _ (T.jet_le I s (d i) g))).trans
    (matrix_whole T I g R)

theorem sheet_mono (d : α → ℕ) (R : Matrix α α P.R) :
    Monotone (sheet T I s d R) :=
  fun _ _ h => pull_mono _ (Finset.sup_mono_fun fun i _ => pull_mono _ (T.jet_mono I s (d i) h))

theorem sheet_mul (d : α → ℕ) (R M : Matrix α α P.R) (g : Strip b) :
    (sheet T I s d R g).pull (matrixAct T M) = sheet T I s d (R*M) g :=
  (matrix_pull_mul ..).symm

theorem axis_le [DecidableEq α] (hs : s.1 ≤ b.shifts) (d : α → ℕ)
    (R : Matrix α α P.R) (i k : α) (hi : 0 < d i) (hj : 2*d i ≤ b.n)
    (hk : P.ev s (R i k) ≠ 0) (hz : ∀ j, j ≠ k → P.ev s (R i j) = 0) (g : Strip b) :
    (T.jet I s 1 (g.tilt (P.w s (R i k)))).pull (axis T k) ≤ sheet T I s d R g := by
  let Q := T.jet I s 1 g
  have hq := T.stable_jet I s 1 g
  let x (j) := term T (R i j) (axis T j)
  have h (j) (hn : j ≠ k) : Q.pull (x j) = ⊥ := by
    have he := T.C.kill_dvd (T.kill_one I hs g) ((P.ker s _).mp (hz j hn))
    rw [show Q.pull (x j) = (T.C.star (R i j) Q).pull (axis T j) from
        (pull_pull Q (T.C.act (R i j)) _).symm,show Q = _ from rfl,he,pull_bot]
  have h₀ (S : Finset α) (hn : k ∉ S) : Q.pull (∑ j ∈ S, x j) ≤ ⊥ := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty,pull_zero]
    | @insert j S hj ih =>
      rw [sum_insert hj]
      exact (pull_add_le Q _ _).trans (sup_le (h j (fun e => hn (e ▸ mem_insert_self j S))).le
        (ih (fun hh => hn (mem_insert_of_mem hh))))
  rw [← T.one_scalar I hs hk,Coeff.star,pull_pull]
  change Q.pull (x k) ≤ _
  refine pull_remove T I Q _ hq (g:=∑ j ∈ univ.erase k, x j) ?_
    ((h₀ _ (notMem_erase _ _)).trans bot_le)
  rw [add_sum_erase _ x (mem_univ k),sheet,pull_finset_sup]
  refine Finset.le_sup_of_le (mem_univ i) ?_
  rw [pull_pull]
  exact pull_mono (word T (axis T) (R i)) (jet_order T I hs hj hi g)

theorem tilt_chain (g : Strip b) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (g.tilt c).tilt d = g.tilt (c+d) := by
  refine Strip.ext_pos fun r hr => ?_
  rw [Strip.tilt_apply _ hd hr,Strip.tilt_apply _ hc hr,Strip.tilt_apply _ (add_nonneg hc hd) hr,
    add_div,← sub_sub,← max_sub_sub_right]
  have h := div_nonneg hd hr.le
  grind

end
end Erdos137.Price
#print axioms Erdos137.Price.axis_le
