import PricePriorCold
import ScalarFramePriorRollover
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] {A : Env X}
  {ι : Type} [Fintype ι] (a : ι → Track E A) (s : Finset ι)

def archived := ∑ i ∈ s, (a i).old
def archivedCost := ∑ i ∈ s, (a i).sector.mass * (a i).height * (a i).band.len

omit [Fintype ι] in
theorem archived_cold (v : FinPlace E) (hh : ∀ i ∈ s, 0 ≤ (a i).height) :
    WarmUB v 0 (archived a s) 0 (archivedCost a s) := by
  have h := WarmUB.sum (S:=s) fun i hi => cold_marker (a i).typed v (a i).band (hh i hi)
  rw [sum_const_zero] at h
  have he : archivedCost a s = ∑ i ∈ s, (a i).sector.mass * ((a i).band.len * (a i).height) :=
    sum_congr rfl fun i _ => by ring
  rw [he]
  exact h

omit [Finite X] [Nonempty X] in
theorem archived_add : archived a s + archived a sᶜ = Track.archive a :=
  Finset.sum_add_sum_compl _ _

omit [Finite X] [Nonempty X] in
omit [NumberField E] in
theorem archivedCost_add : archivedCost a s + archivedCost a sᶜ = archivedCost a univ :=
  Finset.sum_add_sum_compl _ _

omit [Fintype ι] in
theorem archived_seen {v : FinPlace E} (L : ScaledModel v 0) {W : Test E A}
    (h : ∀ i ∈ s, ((a i).old.read L) ≤ W.read L) :
    (archived a s).read L ≤ W.read L := by
  rw [archived,Test.read_sum]
  exact Finset.sup_le h

section
variable {v : FinPlace E} {J : Type} {j : ι → J} {ix : J → Type} [∀ j, Fintype (ix j)]
  (z : ∀ j, Step v (ix j)) (I : J → Sector)
  (f : J → X → 𝓞 E) (hf : ∀ k, A.Typed (I k) (f k))
  (g : ι → Gal(E/ℚ)) (D : ι → Band) (H : ι → ℝ)
omit [Finite X] [Nonempty X] in
theorem archived_capacity :
    archivedCost (Alphabet.tracks z I f hf j g D H) univ = Alphabet.capacity I j D H := rfl
end
end
end Erdos137.Price
#print axioms Erdos137.Price.archived_cold
#print axioms Erdos137.Price.archived_capacity
