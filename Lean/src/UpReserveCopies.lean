import UpReserveBound
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X Z : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J β : Type} [Fintype J] [Fintype β] {c : J → Cut} {z : J → Z → β → 𝓞 E}



variable (W : WindowPrice.System E) (T : Test E B) {f : J → Z → 𝓞 E}
    (hf : ∀ j, B.Typed (c j).I (f j)) (d₀ : J → ℝ)
    (H : ℝ) (m : ℕ)
abbrev family (β : Type) [Fintype β] (B : Env Z) := Env.pi fun _ : β => B

def copies (β : Type) [Fintype β] (T : Test E B) : Test E (family β B) :=
  ∑ i : β, T.pull (show (family β B).Local B (fun x => x i) from fun _ _ _ h => h i)

def each (β : Type) (f : J → Z → 𝓞 E) (j : J) (x : β → Z) (i : β) := f j (x i)

include hf in
theorem each_typed (β : Type) [Fintype β] (j : J) : (family β B).Typed (c j).I (each β f j) :=
  fun _ _ h => funext fun i => hf j (h i)

def taps₁ (d : J → ℝ) (m : ℕ) := ∑ j, Test.tap ⟨c j,f j,hf j,m⟩ (d j)

theorem copies_cost (β : Type) [Fintype β] :
    W.C.cost (copies β T) = (Nat.card β:ℝ)*W.C.cost T := by
  unfold copies
  rw [W.C_transfer.cost_pi (A:=fun _ : β => B) (fun _ => T)]
  simp [Nat.card_eq_fintype_card]

theorem copy_stamps (β : Type) [Fintype β] :
    copies β (taps₁ hf d₀ m) = ∑ j, stamp (each_typed hf β j) (d₀ j) m := by
  unfold copies taps₁ stamp
  simp only [map_sum]
  rw [sum_comm]
  rfl

theorem copy_add (β : Type) [Fintype β] (V : Test E B) :
    copies β (T + V) = copies β T + copies β V := by
  simp only [copies,map_add,sum_add_distrib]

theorem cost_foot (β : Type) [Fintype β] :
    W.C.cost (copies β T + footing (each_typed hf β) d₀ H m) =
    (Nat.card β:ℝ)*W.C.cost (T + (taps₁ hf d₀ 0 + taps₁ hf (fun _ => H) m)) := by
  rw [← copies_cost,copy_add,copy_add,copy_stamps,copy_stamps]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.cost_foot

