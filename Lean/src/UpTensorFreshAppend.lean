import UpTensorFreshGate

namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}





theorem Separated.fleet_append [Fintype S] {ℓ : ℝ} (b : Module.Basis S ℤ (𝓞 K))
    (F : Fleet A x e H weight I d T J s) (q : Q)
    (C : Circuit K P n e weight I d T J) (hh : 0 ≤ H q) (hs : 0 ≤ ℓ)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x q l y i))
    (hT : 1 < T.card) (hf : Separated F.out) :
    Separated (F.append b q C hh hs ht).out := by
  obtain ⟨B,hB,hne,u,hu,y,hy⟩ := C.private_output b hh hs (through_typed ht F.work) hT
  refine hf.insert q u y _ ?_ ?_
  · intro z
    simp only [Fleet.append,ite_true,eq_self]
    exact hy z
  intro i hi z
  simp only [Fleet.append,hi,ite_false]
  exact congrArg (F.out i) (hu z)

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Separated.fleet_append
