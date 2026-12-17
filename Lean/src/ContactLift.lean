import ContactDivide
import RelativeDoubled

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} (Q : Prism p E) {ι : F →+* E} {φ : F →+* ℂ_[p]} (m : ℕ)

def liftCut (σ : fiber ι φ) (S : Finset (fiber ι φ)) :=
  ∑ τ ∈ S, Scalar.price (Q.ev (m,σ.val) (Q.eta (m,τ.val)))

theorem lift_price (σ : fiber ι φ) (S : Finset (fiber ι φ)) (y : Q.R)
    (hne : Q.ev (m,σ.val) y ≠ 0)
    (hz : ∀ τ ∈ S, Q.ev (m,τ.val) y = 0) :
    liftCut Q m σ S ≤ Scalar.price (Q.ev (m,σ.val) y) := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    simp only [liftCut,sum_empty,Scalar.price]
    exact neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Q.norm_ev_le_one ..))
  | @insert τ S hτ ih =>
    obtain ⟨z,rfl⟩ := (Q.ker ..).mp (hz τ (mem_insert_self ..))
    rw [map_mul] at hne ⊢
    have ht : ∀ ρ ∈ S, Q.ev (m,ρ.val) z = 0 := by
      intro ρ hρ
      have h := hz ρ (mem_insert_of_mem hρ)
      rw [map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (Q.ev_eta_ne fun he =>
        hτ ((Subtype.ext (congrArg Prod.snd he) : ρ = τ) ▸ hρ))
    rw [liftCut,sum_insert hτ,Scalar.price_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    exact add_le_add le_rfl (ih z (right_ne_zero_of_mul hne) ht)

variable {Q m} (A : Along ι P Q)

theorem parameter_price (hF : Module.finrank ℚ F = 2)
    (σ : fiber ι φ) {r : Q.R} (hr : A.factor m φ = Q.eta (m,σ.val)*r) :
    Q.ev (m,σ.val) r ≠ 0 ∧
    liftCut Q m σ (univ.erase σ) ≤ Scalar.price (Q.ev (m,σ.val) r) := by
  have ha := A.associated_factor hF m φ
  have hp : Associated (∏ τ : fiber ι φ, Q.eta (m,τ.val)) (A.factor m φ) := by
    simpa only [Finset.prod_coe_sort (fiber ι φ) (fun τ => Q.eta (m,τ))] using ha
  rw [← mul_prod_erase univ (fun τ : fiber ι φ => Q.eta (m,τ.val)) (mem_univ σ),hr] at hp
  obtain ⟨u,hu⟩ := hp
  rw [mul_assoc] at hu
  have hh := (mul_cancel_left_mem_nonZeroDivisors (Q.eta_regular _)).mp hu
  have hn : Q.ev (m,σ.val) r ≠ 0 := by
    rw [← hh,map_mul,map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) ((u.isUnit.map _).ne_zero)
    intro τ hτ
    exact Q.ev_eta_ne (fun e => (mem_erase.mp hτ).1 (Subtype.ext (congrArg Prod.snd e.symm)))
  refine ⟨hn,lift_price Q m σ _ _ hn ?_⟩
  intro τ hτ
  have h := A.zero m (mem_fiber.mp τ.property)
  rw [hr,map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Q.ev_eta_ne fun e =>
    (mem_erase.mp hτ).1 (Subtype.ext (congrArg Prod.snd e)))

end
end Erdos137.Relative
#print axioms Erdos137.Relative.parameter_price
