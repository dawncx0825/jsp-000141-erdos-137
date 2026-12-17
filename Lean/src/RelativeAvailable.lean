module
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.Jets.PrismLift
public import OAI.NumberTheory.Beal.Profile.Rules
import all OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.Main

/-!
Specialization of OpenAI math d8a83e95 Jets/Lower.lean, Apache License 2.0.
Retain the chosen lifted prism instead of separately choosing one per place.
-/

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build

public theorem available_fixed [Profiles] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) (Q : Prism v.resPrime E) (hQ : Q.Lifts) : Available v Q := by
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hQ
  exact ⟨_,realized hκ hC⟩

end Erdos364.Relative
