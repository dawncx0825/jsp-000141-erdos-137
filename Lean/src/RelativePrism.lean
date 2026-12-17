module
public import OAI.NumberTheory.Beal.Jets.PrismLift
import all OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.FontaineWitt

/-!
A pair of prisms on the same Fontaine ring.
The arithmetic constants are functorial in the number field.
-/

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]

public structure Along (i : F →+* E) (P : Prism p F) (Q : Prism p E) where
  map : P.R →+* Q.R
  xi (m : ℕ) : map (P.xi m) = Q.xi m
  ev (m : ℕ) (σ : E →+* ℂ_[p]) (x : P.R) : Q.ev (m,σ) (map x) = P.ev (m,σ.comp i) x

variable [IsGalois ℚ F] [IsGalois ℚ E]

private def change (A : Fontaine p) (i : F →+* E) : Along i (A.prism F) (A.prism E) where
  map := A.pair (A.incl E) ((A.const E).comp (RingOfIntegers.mapRingHom i))
  xi m := by
    change A.pair _ _ (A.incl F _) = A.incl E _
    rw [A.pair_incl]
  ev m σ x := by
    have he : (A.ev m σ).comp (A.pair (A.incl E)
        ((A.const E).comp (RingOfIntegers.mapRingHom i))) = A.ev m (σ.comp i) := by
      apply A.pair_ext
      · intro t
        rw [RingHom.comp_apply,A.pair_incl,A.ev_incl,A.ev_incl]
      · intro t
        rw [RingHom.comp_apply,A.pair_const,RingHom.comp_apply,A.ev_const,
          A.ev_const,RingOfIntegers.mapRingHom_apply,RingHom.comp_apply]
    exact RingHom.congr_fun he x

public theorem joint_prisms (p : Nat.Primes) (F E : Type) [Field F] [Field E]
    [NumberField F] [NumberField E] [IsGalois ℚ F] [IsGalois ℚ E] :
    ∃ (P : Prism p F) (Q : Prism p E), P.Lifts ∧ Q.Lifts ∧
      (∀ i : F →+* E, Nonempty (Along i P Q)) ∧ (∀ t : E →+* E, Nonempty (Along t Q Q)) := by
  obtain ⟨A⟩ := nonempty_fontaine p
  exact ⟨A.prism F,A.prism E,A.lifts F,A.lifts E,fun i => ⟨change A i⟩,fun t => ⟨change A t⟩⟩

end Erdos364.Relative
