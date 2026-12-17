import UpTensorFreshSplit

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}


/-- A non-leaf root always writes to a fresh box, independently of
the old input and of every other output. -/
def Runtime.privateOutput (R : Runtime A x e h weight I d T J) : Prop :=
  ∃ D : Type, Finite D ∧ Nonempty D ∧ ∃ u : R.work.Y ≃ X × D,
    (∀ z, R.work.proj z = (u z).1) ∧ ∃ f : D → Vec K n, ∀ z, R.out z = f (u z).2

variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
theorem Circuit.private_output (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)) (hT : 1 < T.card) :
    (C.run b hh hs ht).privateOutput := by
  cases C with
  | leaf => simp at hT
  | @gate d T U a he hd C D B =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    have hf : (Y.work.join Z.work).Flat :=
      (C.flat b hh hs ht).comp (D.flat b hh hs (through_typed ht Y.work))
    obtain ⟨V,hV,hv,u,hu⟩ := hf
    let O := Fresh (fun _ : Fin n => radius b (Runtime.product a Y Z B)) ℓ S
    refine ⟨V × O,inferInstance,inferInstance,
      (Equiv.prodCongr u (Equiv.refl O)).trans (Equiv.prodAssoc _ _ _),?_,
      fun t => t.2.val b,fun _ => rfl⟩
    intro z
    exact hu z.1

end
end Erdos137.Scalar.Frame.Cold.Shadow
#print axioms Erdos137.Scalar.Frame.Cold.Shadow.Circuit.private_output
