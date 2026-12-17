import ScalarFrameFeeStep

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e δ w W L B : ℝ} {n d : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

def freshMass (S : ι → Sector) := (ds.map fun a => additional a S load).sum
def increase (b : Module.Basis Z ℤ (𝓞 K)) := (ds.map fun a => growth b a).sum

theorem freshMass_nonneg : 0 ≤ freshMass ds S := by
  induction ds with
  | nil => simp [freshMass]
  | cons a ds ih =>
    rw [show freshMass (a::ds) S = additional a S load + freshMass ds S by simp [freshMass]]
    exact add_nonneg (fresh_nonneg a) ih

theorem increase_nonneg : 0 ≤ increase ds F.b := by
  induction ds with
  | nil => simp [increase]
  | cons a ds ih =>
    rw [show increase (a::ds) F.b = growth F.b a + increase ds F.b by simp [increase]]
    exact add_nonneg (growth_nonneg F.b a) ih

def ordered (δ : ℝ) :=
  ds.Pairwise fun a a' => ∀ j i k, a'.κ ≤ δ * (a.tiles.B j i k).lo

set_option maxHeartbeats 900000 in
theorem budget_le (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hu : w + increase ds F.b ≤ W)
    (hl : accumulated u load + freshMass ds S ≤ L)
    (hold : ∀ a ∈ ds, ∀ i, a.κ ≤ δ * (u.bands i).lo)
    (ho : ordered ds δ) (hb : ∀ a ∈ ds, log a.v.resPrime.val ≤ B)
    (hh : ∀ a ∈ ds, FitsPeriod a.s a.tiles δ) :
    mixedBudget F S w (accumulated u density) (accumulated u correction) ds ≤
      ds.length * (circuitFee F W + δ * L * multiplier F B W) +
      freshMass ds S * (3*δ*t) := by
  induction ds generalizing u w with
  | nil => simp [mixedBudget,freshMass]
  | cons a ds ih =>
    obtain ⟨hp,ho⟩ := List.pairwise_cons.mp ho
    rw [show increase (a::ds) F.b = growth F.b a + increase ds F.b by
      simp [increase]] at hu
    rw [show freshMass (a::ds) S = additional a S load + freshMass ds S by
      simp [freshMass]] at hl ⊢
    have hup : w + growth F.b a + increase ds F.b ≤ W := by rwa [add_assoc]
    have hlp : accumulated (append u a) load + freshMass ds S ≤ L := by
      rw [accumulated_append,add_assoc]
      exact hl
    have hstep := estimate_le u a F
      ((le_add_of_nonneg_right (add_nonneg (fresh_nonneg a) (freshMass_nonneg (S:=S) ds))).trans hl)
      ((le_add_of_nonneg_right (add_nonneg (growth_nonneg F.b a) (increase_nonneg ds F))).trans hu)
      hw hδ (hold a (.head _)) (hb a (.head _)) ht (hh a (.head _))
    have hs : ∀ a' ∈ ds, ∀ i, a'.κ ≤ δ * ((append u a).bands i).lo := by
      intro a' ha'
      rintro (i|⟨j,i,k⟩)
      · exact hold a' (.tail _ ha') i
      · exact hp a' ha' j i k
    have hn := ih (append u a) (add_nonneg hw (growth_nonneg F.b a)) hup hlp hs ho
      (fun a' ha' => hb a' (.tail _ ha')) (fun a' ha' => hh a' (.tail _ ha'))
    rw [accumulated_append,accumulated_append] at hn
    rw [mixedBudget,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (add_le_add hstep hn).trans_eq (by ring)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms budget_le
