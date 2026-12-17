import UpTensorJoinStep
import ScalarFrameFeeStep

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h w : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}

abbrev JointPass (K : Type) [Field K] [NumberField K] (p : Q → P → Fin n → ι) (t : ℝ) :=
  Pass K ι (fun (_ : Unit) (z : Q × P) => p z.1 z.2) t

variable [Fintype ι] (u : Tape K ι S t) (a : JointPass K p t) (ds : List (JointPass K p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

def gain (a : JointPass K p t) (T : Finset P) (q : Q) := ∏ l ∈ T, a.m (q,l)

variable [Profiles] [IsGalois ℚ K] [NeZero n]
    (B : WindowPrice.System K) (ht : 0 ≤ t)
    (hu : ∀ q, h ≤ levelTop (H q) d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)

set_option maxHeartbeats 2000000 in
include ht hu hv in
theorem joint_step (hm : ∀ j, (r j).m = 0 ∨ ¬ a.v.resPrime.val ∣ (r j).m)
    (hr : ∀ j, (r j).t ≤ h) (hrw : ∀ j, OnRow (gain a T) (r j)) (hw : size F.b u ≤ w) :
    (current u F hs).net B r ≤ (current (append u a) F hs).net B r +
      mixedEstimate a F S w (accumulated u density) (accumulated u correction) := by
  let hx := typedBefore S u.f u.typed p hs
  let hy := typedBefore S (enlarge a.s u.f) (Alphabet.typed a.s S u.f u.typed) p hs
  have hc := F.twins hx hy hu
  have hj := rowTransition a.s S u.f u.typed a.tiles u.key u.act u.bands u.top p
    (fun q l => a.m (q,l)) r (F.run hx) (F.run hy) a.s B F.D a.pos a.unit ht hc
    (fun q l => a.common () (q,l)) u.low hv hm hr hrw (gap a) (fun j i => by unfold gap; linarith)
  exact hj.trans (add_le_add le_rfl (add_le_add (add_le_add
    (add_le_add ((F.spec hx).2.2.1.trans (allowance_le u F p hw))
      (loss_bound u a)) (old_bound F.b u a hw)) le_rfl))

set_option maxHeartbeats 1500000 in
include ht hu hv in
theorem joint_list (hm : ∀ j, legal ds (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hrw : ∀ a ∈ ds, ∀ j, OnRow (gain a T) (r j)) (hw : size F.b u ≤ w) :
    (current u F hs).net B r ≤ (current (play u ds) F hs).net B r +
      mixedBudget F S w (accumulated u density) (accumulated u correction) ds := by
  induction ds generalizing u w with
  | nil => simp [play,mixedBudget]
  | cons a ds ih =>
    have hj := joint_step u a F hs B ht hu hv r (fun j => (legal_cons.mp (hm j)).1)
      hr (hrw a (List.mem_cons_self ..)) hw
    have hz := ih (append u a) (fun j => (legal_cons.mp (hm j)).2)
      (fun y hy => hrw y (List.mem_cons_of_mem _ hy)) ((append_size F.b u a).trans (add_le_add hw le_rfl))
    rw [accumulated_append,accumulated_append] at hz
    rw [mixedBudget,add_comm (mixedEstimate ..),← add_assoc]
    exact hj.trans (add_le_add hz le_rfl)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms joint_step
#print axioms joint_list
