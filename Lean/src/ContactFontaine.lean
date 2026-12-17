module
public import RelativePrism
import all RelativePrism
import all OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.FontaineWitt
public import OAI.NumberTheory.Beal.Jets.PrismLift

namespace Erdos137.Relative
open NumberField OAI.NumberTheory.Beal.Jets Erdos364.Relative

public def TeichDivisible {p : Nat.Primes} {F : Type} [Field F] [NumberField F]
    (P : Prism p F) : Prop :=
  ∀ (i : Slot p F) (x y : P.R), P.isTeich x → P.isTeich y →
    ‖P.ev i y‖ ≤ ‖P.ev i x‖ → x ∣ y

private theorem comparable {p : Nat.Primes} (A : Fontaine p)
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    TeichDivisible (A.prism F) := by
  rintro ⟨s,σ⟩ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h
  change ‖A.ev s σ (A.incl F y)‖ ≤ ‖A.ev s σ (A.incl F x)‖ at h
  rw [A.ev_incl,A.ev_incl,A.atShift_T _ hy,A.atShift_T _ hx,norm_pow,norm_pow] at h
  exact map_dvd (A.incl F) (A.T_dvd hx hy
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      (pow_ne_zero _ p.prop.ne_zero)).mp h))

public theorem jointComparable (p : Nat.Primes) (F E : Type) [Field F] [Field E]
    [NumberField F] [NumberField E] [IsGalois ℚ F] [IsGalois ℚ E] :
    ∃ (P : Prism p F) (Q : Prism p E), P.Lifts ∧ Q.Lifts ∧
      TeichDivisible P ∧ TeichDivisible Q ∧
      (∀ i : F →+* E, ∃ A : Along i P Q,
        ∀ m x, A.map (P.teich m x) = Q.teich m x) ∧ (∀ t : E →+* E, Nonempty (Along t Q Q)) := by
  obtain ⟨A⟩ := nonempty_fontaine p
  refine ⟨A.prism F,A.prism E,A.lifts F,A.lifts E,comparable A F,comparable A E,
    fun i => ⟨Erdos364.Relative.change A i,?_⟩, fun t => ⟨Erdos364.Relative.change A t⟩⟩
  intro m x
  change A.pair _ _ (A.incl F (A.br m x)) = A.incl E (A.br m x)
  rw [A.pair_incl]

end Erdos137.Relative
#print axioms Erdos137.Relative.jointComparable
