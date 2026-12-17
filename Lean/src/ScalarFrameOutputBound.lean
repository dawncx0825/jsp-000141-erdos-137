import ScalarFrameOutputMeter
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Real (log exp)
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h w : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)
    (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

def estimate (S : ι → Sector) (w D C : ℝ) :=
  circuitFee F w + D * (a.κ * log a.v.resPrime.val) +
  a.κ * ((C + D * (w + archLoss F.b + log 2 / 2)) / a.v.place.weight) +
    spill (S:=S) a

/-- Three reals suffice to budget the entire experiment before choosing
any query or constructing any intermediate product environment. -/
def budget (S : ι → Sector) : ℝ → ℝ → ℝ → List (Pass K ι p t) → ℝ
  | _, _, _, [] => 0
  | W, D, C, a::as => estimate a F S W D C +
      budget S (W + growth F.b a) (D + additional a S density)
        (C + additional a S correction) as

theorem bill_le (hw : size F.b u ≤ w) :
    bill u a F ≤ estimate a F S w (accumulated u density) (accumulated u correction) :=
  add_le_add (add_le_add (add_le_add (allowance_le u F p hw)
    (loss_bound u a)) (old_bound F.b u a hw)) le_rfl

theorem total_le (hw : size F.b u ≤ w) :
    total F u ds ≤ budget F S w (accumulated u density) (accumulated u correction) ds := by
  induction ds generalizing u w with
  | nil => rw [total,budget]
  | cons a ds ih =>
    rw [total,budget]
    refine add_le_add (bill_le u a F hw) ?_
    have h := ih (append u a) ((append_size F.b u a).trans (add_le_add hw le_rfl))
    rw [accumulated_append,accumulated_append] at h
    exact h

variable [Profiles] [Nonempty Q] [NeZero n]
    (B : WindowPrice.System K) (ht : 0 ≤ t)
    (hu : ∀ q, h ≤ levelTop (H q) d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)

include ht hu hv in
theorem route_bound {R : Type} (r : R → Query K (Q → Vec K n) J)
    (hm : ∀ j, legal ds (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hw : size F.b u ≤ w) :
    Route B r (current u F hs) (current (play u ds) F hs)
      (budget F S w (accumulated u density) (accumulated u correction) ds) :=
  (route u ds F hs B ht hu hv r hm hr).mono (total_le u ds F hw)

include ht hu hv in
theorem level_bound [IsGalois ℚ K] (lower : Lower K)
    {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)
    (hm : ∀ j, legal ds (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hw : size F.b u ≤ w) :
    (current u F hs).net B r ≤ (current (play u ds) F hs).net B r +
      budget F S w (accumulated u density) (accumulated u correction) ds :=
  (route_bound u ds F hs B ht hu hv r hm hr hw).level lower

set_option maxHeartbeats 1500000 in
include ht hu hv in
theorem launch_bound {R : Type} (r : R → Query K (Q → Vec K n) J)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (f : ι → X → 𝓞 K)
    (hf : ∀ j, A.Typed (S j) (f j))
    (F₀ : Fleet A (Alphabet.before f p) e H weight I d T J univ)
    (hrob : Robust F₀.work) (hver : Verified F₀ F.D)
    (hm : ∀ j, legal (a::ds) (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hw : size F.b (blank f hf t) ≤ w) :
    Route B r (page F₀ 0 0) (current (play (blank f hf t) (a::ds)) F hs)
      (F₀.work.err + spill (S:=S) a +
       budget F S (w + growth F.b a) (additional a S density) (additional a S correction) ds) := by
  refine (launch_route ds F hs B ht hu hv r f hf F₀ hrob hver a hm hr).mono (add_le_add le_rfl ?_)
  have h := total_le (append (blank f hf t) a) ds F
    ((append_size F.b (blank f hf t) a).trans (add_le_add hw le_rfl))
  have empty (r : Sector → Band → ℝ) : accumulated (blank f hf t) r = 0 := by
    exact sum_eq_zero fun b _ => (show Empty from b).elim
  rw [accumulated_append,accumulated_append,empty,empty,zero_add,zero_add] at h
  exact h

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms total_le
#print axioms route_bound
#print axioms level_bound
#print axioms launch_bound
