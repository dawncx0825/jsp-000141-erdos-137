import JSP300.CoverFieldLocal
import OAI.NumberTheory.Beal.Jets.Prism
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

noncomputable section

namespace Erdos364.CoverField
open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Stability Real

variable {p : Nat.Primes} {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra E K] (σ : E →+* ℂ_[p])

def atPlace (σ : E →+* ℂ_[p]) : FinitePlace E := (PPlace.ofHom p σ).val.mathlib

def atDegree (σ : E →+* ℂ_[p]) : ℕ := (PPlace.ofHom p σ).val.deg

theorem atDegree_pos : 0 < atDegree σ := FinPlace.deg_pos _

theorem atPlace_eq (x : E) : atPlace σ x = ‖σ x‖ ^ atDegree σ := by
  unfold atPlace atDegree
  rw [← FinPlace.abv_pow_deg,PPlace.abv_ofHom]

theorem atPlace_order (x y : E) : atPlace σ x ≤ atPlace σ y ↔ ‖σ x‖ ≤ ‖σ y‖ := by
  rw [atPlace_eq,atPlace_eq,pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (atDegree_pos σ).ne']

theorem atPlace_unit (x : E) : atPlace σ x ≤ 1 ↔ ‖σ x‖ ≤ 1 := by
  simpa only [map_one,norm_one] using atPlace_order σ x 1

theorem norm_prime (p : Nat.Primes) : ‖(p.val:ℂ_[p])‖ = (p.val:ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap',Padic.norm_p]

theorem norm_prime_lt (p : Nat.Primes) : ‖(p.val:ℂ_[p])‖ < 1 := by
  rw [norm_prime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

theorem atPlace_above : atPlace σ ∈ above E p.val := by
  rw [above,dite_eq_right p.prop.ne_zero,mem_places,atPlace_eq,map_natCast]
  exact (pow_lt_one₀ (norm_nonneg _) (norm_prime_lt p) (atDegree_pos σ).ne').ne

theorem ell_atPlace : ell (atPlace σ) p.val =
    (atDegree σ : ℝ) / degree E * log p.val := by
  rw [ell,atPlace_eq,map_natCast,log_pow,norm_prime,log_inv]
  ring

theorem extend_padic : ∃ τ : K →+* ℂ_[p], ∀ x : E, τ (algebraMap E K x) = σ x := by
  let : Algebra E ℂ_[p] := σ.toAlgebra
  let τ : K →ₐ[E] ℂ_[p] := IsAlgClosed.lift
  exact ⟨τ.toRingHom,τ.commutes⟩

end Erdos364.CoverField
