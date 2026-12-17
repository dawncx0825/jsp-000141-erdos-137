import GeomReduceAux

/- Induction on the masks in the ordinary summand. The new noise
   factor is uniform and independent of every paid mark and extra row. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Filter
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {X Z : Type}
  {A : Env X} (B : Env Z) {κ : ℝ} {P : WindowPrice.System K}
  {f : ℕ → ℝ → ℝ} {n : ℕ}

namespace Reduction

def marks (M : Batch K A) : Batch K (A.prod B) where
  J := M.J
  d := M.d
  pos := M.pos
  I := M.I
  ω := M.ω
  mass := M.mass
  signal i := M.signal i ∘ Prod.fst
  typed i := (M.typed i).comp Env.local_fst
  top := M.top
  Y := M.Y
  nonneg := M.nonneg

def extra (R : Rows K A) : Rows K (A.prod B) :=
  ⟨R.count,fun i => (R.W i).pull Env.local_fst,R.D,R.top⟩

theorem marks_test (M : Batch K A) :
    (marks B M).test = M.test.pull Env.local_fst := by
  unfold Batch.test
  simp only [map_sum]
  rfl

theorem extra_test (R : Rows K A) (hk : 0 < κ) :
    (extra B R).test hk = (R.test hk).pull Env.local_fst := by
  unfold Rows.test
  simp only [map_sum]
  rfl

theorem marks_admissible [Finite X] [Finite Z] [Nonempty Z]
    {M : Batch K A} (h : M.Admissible) : (marks B M).Admissible := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  have hu : @univ (X × Z) (Fintype.ofFinite _) =
      (univ : Finset X) ×ˢ (univ : Finset Z) := by ext; simp
  unfold Batch.Admissible
  simp only [hu,expect_product,marks,Function.comp_apply,Fintype.expect_const]
  exact h

theorem extra_literal {t : Test K A} (ht : t.Literal) (R : Rows K A) (hk : 0 < κ) :
    (t + R.test hk).Literal := by
  have add (a b : Test K A) (ha : a.Literal) (hb : b.Literal) : (a+b).Literal := by
    intro v h hv
    exact (Multiset.mem_add.mp hv).elim (ha v h) (hb v h)
  refine add _ _ ht ?_
  unfold Rows.test
  refine sum_induction _ Test.Literal add (by simp [Test.Literal]) ?_
  intro i _
  simp [Test.Literal,Test.win,Test.run]

variable [Finite X] [Nonempty X]

theorem target_tap (t : Test K A) (g : Fin n → Batch K A) (R : Rows K A)
    (hk : 0 < κ) (a : Tap K A) (d : ℝ) :
    Target P f ⟨t + Test.tap a d,n,g⟩ R hk ↔
      WindowPF P κ ((t + ∑ i, (g i).test) + R.test hk + Test.tap a d)
        (κ*t.fee + (∑ i, (g i).cost κ f) + κ*(R.test hk).fee) := by
  unfold Target Plan.test Plan.budget
  rw [add_right_comm t (Test.tap a d),add_right_comm _ (Test.tap a d)]
  simp

end Reduction
open Reduction

set_option maxHeartbeats 600000 in
theorem reduce_target [Finite X] [Nonempty X] [Profiles] (hk : 0 < κ)
    (h : ∀ {Z : Type} [Finite Z] [Nonempty Z] {B : Env Z} (G : Plan K B),
      G.rest.Pure → G.rest.Literal → (∀ j, (G.group j).Admissible) →
      ∀ R : Rows K B, Target P f G R hk)
    (G : Plan K A) (hp : G.rest.Pure) (hg : ∀ i, (G.group i).Admissible)
    (R : Rows K A) : Target P f G R hk := by
  rcases G with ⟨t,n,g⟩
  change t.Pure at hp
  change ∀ i, (g i).Admissible at hg
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    by_cases hl : t.Literal
    · exact h _ hp hl hg R
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a,d,hm,hbad⟩ := hl
    obtain ⟨t',ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add,add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    rw [target_tap]
    by_cases ha : a.m = 0
    · apply residue hk _ a d ha
      intro m
      rw [← target_tap]
      refine ih _ ?_ R (t' + Test.tap {a with m := m+1} d) g ?_ hg rfl
      · simp [← he,fuel_run,weight,ha]
      · simpa [Test.Pure] using hp
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J',T,s,hi,hj⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha,e⟩)
      apply unmask hk _ a d s hi
      let B := Env.atom T (ModO K a.m)
      have ht : (Test.pull (Env.local_fst (B := B)) t' + Test.tap (grow a s hi) d).Pure := by
        simpa [Test.Pure,all_pull] using hp
      have hlt : fuel (Test.pull (Env.local_fst (B := B)) t' + Test.tap (grow a s hi) d) < k := by
        simpa [← he,fuel_run,weight,fuel_pull,grow] using hj
      have hs := ih _ hlt (extra B R)
        (Test.pull (Env.local_fst (B := B)) t' + Test.tap (grow a s hi) d)
        (fun i => marks B (g i)) ht (fun i => marks_admissible B (hg i)) rfl
      rw [target_tap] at hs
      simp only [marks_test,extra_test,fee_left] at hs
      simp only [map_add,map_sum]
      exact hs

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.reduce_target
#print axioms Erdos137.Relative.Joint.Reduction.extra_literal
