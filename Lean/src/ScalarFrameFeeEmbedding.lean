import ScalarFrameFeeFinal
import ScalarFrameCarryInput
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section
variable {K ι P Q : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t X B ω R : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t) (ds : List (Pass K ι p t))

def conversion (K : Type) [Field K] [NumberField K] :=
  (Carry.radius_control K).choose + multCost (RingOfIntegers.basis K) + log 2

theorem conversion_le (K : Type) [Field K] [NumberField K] :
    (Carry.radius_control K).choose ≤ conversion K :=
  (le_add_of_nonneg_right (mult_nonneg (RingOfIntegers.basis K))).trans
    (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))

theorem initial_le (hx : ∀ j (z : u.X) (σ : K →+* ℂ), ‖σ (u.f j z)‖ ≤ exp X) :
    size (RingOfIntegers.basis K) u ≤ conversion K + max 0 X :=
  ((Carry.radius_control K).choose_spec.2
    (m:=1) (fun z : ι × u.X => fun _ => u.f z.1 z.2) X (fun z _ => hx _ _)).trans
      (add_le_add (conversion_le K) le_rfl)

theorem growth_le (hb : log a.v.resPrime.val ≤ B)
    (hm : ∀ j (σ : K →+* ℂ), ‖σ (a.s j).factor‖ ≤ exp B) :
    growth (RingOfIntegers.basis K) a ≤ conversion K + B := by
  have ht := (Carry.radius_control K).choose_spec
  have hp := (log_prime_pos _).le.trans hb
  have hf := ht.2 (m:=1) (fun j _ => (a.s j).factor) B (fun j _ => hm j)
  rw [max_eq_right hp] at hf
  unfold growth factorSize conversion
  apply add_le_of_le_sub_right
  have hc := mult_nonneg (RingOfIntegers.basis K)
  refine max_le ?_ ?_
  · linarith only [hf]
  · linarith only [standard_digit a,hb,hc,ht.1]

theorem cumulative_size
    (hx : ∀ j (z : u.X) (σ : K →+* ℂ), ‖σ (u.f j z)‖ ≤ exp X)
    (hb : ∀ a ∈ ds, log a.v.resPrime.val ≤ B)
    (hm : ∀ a ∈ ds, ∀ j (σ : K →+* ℂ), ‖σ (a.s j).factor‖ ≤ exp B) :
    size (RingOfIntegers.basis K) u + increase ds (RingOfIntegers.basis K) ≤
      conversion K + max 0 X + ds.length*(conversion K+B) := by
  refine add_le_add (initial_le u hx) ?_
  induction ds with
  | nil => simp [increase]
  | cons a ds ih =>
    have hl := growth_le a (hb a (.head _)) (hm a (.head _))
    have ht := ih (fun b h => hb b (.tail _ h)) (fun b h => hm b (.tail _ h))
    rw [show increase (a::ds) (RingOfIntegers.basis K) =
      growth (RingOfIntegers.basis K) a + increase ds (RingOfIntegers.basis K) by simp [increase],
      List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add hl ht).trans_eq (by ring)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms growth_le
#print axioms cumulative_size
