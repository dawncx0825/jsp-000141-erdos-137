import ScalarFrameCarryReceipt
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env Z} {V : Read L.series (fun _ => A)}
  {s b : ℝ}




def charge (a : Rows X) (t : a.ι → ℝ) := ∑ i, (a.tag i).mass * t i * log (Nat.card (a.α i))

structure Deck (A : Env Z) (a : Rows X) (b : Rows Y) where
  e : Z ≃ X × Y
  iso : A.IsIso (a.env.prod b.env) e

namespace Deck
variable {a : Rows X} {d : Rows Y} (D : Deck A a d)

def rows : Rows Z where
  ι := (a.prod d).ι
  α := (a.prod d).α
  tag := (a.prod d).tag
  equiv := D.e.trans (a.prod d).equiv

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] in
theorem iso_rows :
    A.IsIso (Env.pi fun i => Env.atom (D.rows.tag i) (D.rows.α i)) D.rows.equiv :=
  fun _ _ _ => (D.iso _ _ _).trans (a.prod_rel d).symm

def pay (L : ScaledModel v κ) (t : a.ι → ℝ) : Read L.series (fun _ => A) :=
  (Read.pi fun i =>
    (Read.tap (up (Sum.elim t (fun _ : d.ι => 0) i)) (fun _ => id) :
      Read L.series (fun _ => Env.atom (D.rows.tag i) (D.rows.α i)))).comap
      (fun _ => D.rows.equiv)

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem sees_pay {t : a.ι → ℝ} {W : World L.series} {z : W.Val (fun _ => Z)} :
    W.Sees (D.pay L t) z ↔ W.Assigns (fun _ => A) z ∧
      ∀ i, W.At (up (t i)) (fun j w => a.equiv (D.e (z j w)).1 i) := by
  rw [pay,World.sees_comap (.of_forall fun _ => D.iso_rows.local),World.sees_pi]
  constructor
  · intro h
    have ht (i : D.rows.ι) := (World.sees_tap.mp (h.2 i)).2
    exact ⟨h.1,fun i => ht (.inl i)⟩
  · rintro ⟨h,hz⟩
    refine ⟨h,fun i => ?_⟩
    have hx := World.assigns_pi.mp (h.map (.of_forall fun _ => D.iso_rows.local)) i
    refine World.sees_tap.mpr ⟨hx,?_⟩
    cases i with
    | inl i => exact hz i
    | inr i =>
      change W.At (up 0) _
      rw [up_zero]
      exact hx.zero

def schedule {U : Read L.series (fun _ => A)} {t : a.ι → ℝ} (s : ℝ)
    (ht : ∀ i, 0 ≤ t i) (hu : U.UB ⊥ (Asymptotic.const L.U (charge d (fun _ => s) + b)))
    (hw : V ≤ U ⊔ D.pay L t) : ScheduleCost V s where
  I := D.rows.ι
  Y := D.rows.α
  S := D.rows.tag
  equiv := D.rows.equiv
  iso := D.iso_rows
  t := Sum.elim t (fun _ => 0)
  nonneg := by rintro (i|i); exact ht i; exact le_rfl
  extra := charge d (fun _ => s) + b
  pay := (hu.sup_right _).mono hw (by rw [bot_sup_eq]; exact le_rfl)

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem scheduled {U : Read L.series (fun _ => A)} {t : a.ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hu : U.UB ⊥ (Asymptotic.const L.U (charge d (fun _ => s) + b)))
    (hw : V ≤ U ⊔ D.pay L t) :
    (D.schedule s ht hu hw).total = charge a (fun i => t i - s) + b := by
  change (∑ i : a.ι ⊕ d.ι, (Sum.elim a.tag d.tag i).mass *
    (Sum.elim t (fun _ => 0) i - s) * log (Nat.card (Sum.elim a.α d.α i))) +
    (charge d (fun _ => s) + b) = _
  rw [Fintype.sum_sum_type]
  simp only [
    Sum.elim_inl,Sum.elim_inr,charge,zero_sub,mul_neg,neg_mul,sum_neg_distrib]
  ring
end Deck

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
