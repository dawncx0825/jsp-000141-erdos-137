import ScalarFramePriorSwap
import ScalarFramePriorCollect
import ScalarFramePriorImage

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


theorem robust_run (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (C : Circuit K P n e w I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)) :
    Robust (C.run b hh hs ht).work := by
  induction C generalizing X with
  | leaf => exact Robust.start K A
  | @gate d T U a he hd C D B ih ik =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    let f := Runtime.product a Y Z B
    exact ((ih ht).join (ik (through_typed ht Y.work))).join
      (Robust.box b (Runtime.product_typed a Y Z B) (fun _ => radius b f) ℓ
        (Runtime.level_nonneg hh d) (radius_nonneg b f) hs (fun _ => radius_nonneg b f)
        (fun _ => le_rfl) (Shadow.fits b f))


end
end Erdos137.Scalar.Frame.Cold.Prior
