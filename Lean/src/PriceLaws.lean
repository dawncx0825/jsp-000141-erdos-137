import PricePriorEntry
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField ProbeCalculus WindowPrice Profile
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
theorem scaled_laws [Profiles] (L : ScaledModel v κ) : L.WindowLaws := inferInstance
end
end Erdos137.Price
#print axioms Erdos137.Price.scaled_laws
