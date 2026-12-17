/-
Adapted from OpenAI math d8a83e95, NeutralSubstitution/Auxiliary.lean,
Apache 2.0. Each automorphism now has its own bands and row bases.
-/
import NeutralCoercive
import NeutralPeriods

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative.Neutral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open NeutralSubstitution (Row logBand)
open scoped Classical Topology

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable (s : Input R K) (S : Finset (FinPlace K))

structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Gal(K/ℚ) → Fin m → Band
  cover : ∀ σ, OrbitCover (Fintype.card Gal(K/ℚ)) p (D σ)
  χ : Gal(K/ℚ) → Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ σ i j, Admits s σ S d (D σ i) (χ σ i j)

theorem auxiliary (hpnt : PrimeEstimate.Result) (hs : PrimeResult split12) (hi : PrimeResult inert12)
    (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] (s.window.width / 2), ∃ z : Gal(K/ℚ) → ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s S d p m,
          (∀ σ i, B ≤ (a.D σ i).lo) ∧ (∀ σ i, (a.D σ i).lo / (a.D σ i).hi = z σ) := by
  filter_upwards [eventually_all.mpr (fun σ =>
    hasBasis_often s σ S (s.classFor_result hs hi σ) hS)] with d hd
  choose g hg N f hf using hd
  obtain ⟨C, hC, h⟩ := simultaneous hpnt N f hg
    (fun σ t => HasBasis s σ S d (logBand (hg σ) t)) hf
    (Fintype.card_pos (α:=Gal(K/ℚ)))
  refine ⟨fun σ => (exp (g σ))⁻¹, C, hC, fun R => ?_⟩
  obtain ⟨p,hp,m,hm,h'⟩ := h R
  refine ⟨p,hp,m,hm,fun B => ?_⟩
  obtain ⟨t,ht⟩ := h' B
  choose χ hχ using (fun σ i => ((ht σ).1 i).2)
  refine ⟨⟨_,fun σ => (ht σ).2,χ,hχ⟩,fun σ i => ((ht σ).1 i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)),fun σ i => ?_⟩
  change exp _ / (exp (g σ) * exp (t σ i)) = _
  field_simp

end Erdos364.Relative.Neutral
