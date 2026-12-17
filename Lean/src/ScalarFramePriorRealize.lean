import ScalarFramePriorTerm

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n d : ℕ} {e h ℓ : ℝ} {w : P → ℝ} {I : P → Fin n → Sector}
  {T U : Finset P} {J : Sector} [Finite X] [Nonempty X] {A : Env X}
  {x : P → X → Vec K n} [Finite S] (b : Module.Basis S ℤ (𝓞 K))
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}


theorem realize (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (C : Circuit K P n e w I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (z : W.Val (fun _ => (C.run b hh hs ht).work.Y))
    (hz : W.Sees (((C.run b hh hs ht).work.aux.scale 1).read L) z) :
    Term W (fun l t u => x l ((C.run b hh hs ht).work.proj (z t u))) h C
      (fun t u => (C.run b hh hs ht).out (z t u)) := by
  induction C generalizing X with
  | leaf => rfl
  | @gate d T U a he hd C D B ih ik =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    let R := place b (Runtime.product_typed a Y Z B) (Runtime.level_nonneg hh d) hs
    obtain ⟨h₁,h₂⟩ := (Y.work.join Z.work).join_seen R z hz
    obtain ⟨h₃,h₄⟩ := Y.work.join_seen Z.work _ h₁
    have h₅ := value_read b (Runtime.product_typed a Y Z B) (Runtime.level_nonneg hh d) hs z h₂
    rw [one_mul] at h₅
    refine ⟨fun i u => Y.out (Z.work.proj (R.proj (z i u))),
      fun i u => Z.out (R.proj (z i u)),ih ht _ h₃,
      ik (through_typed ht Y.work) _ h₄,h₅.1,?_,h₅.2⟩
    exact hz.assigns.zero.map (fun _ => value b (Runtime.product_typed a Y Z B)
      (Runtime.level_nonneg hh d) hs)

end
end Erdos137.Scalar.Frame.Cold.Prior
