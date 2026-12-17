import ContactCombined
import RelativeFiber

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {ι : F →+* E}

private theorem norm_unit (i : Slot p E) (u : Q.Rˣ) : ‖Q.ev i u‖ = 1 := by
  have h : ‖Q.ev i u‖ * ‖Q.ev i (↑u⁻¹:Q.R)‖ = 1 := by
    rw [← norm_mul,← map_mul,Units.mul_inv,map_one,norm_one]
  exact le_antisymm (Q.norm_ev_le_one ..)
    (h.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) (Q.norm_ev_le_one ..)))

theorem cross_one (A : Along ι P Q) (hF : finrank ℚ F = 2)
    (σ : fiber ι φ) {m k : ℕ} (hm : k < m) :
    ∑ τ : fiber ι φ, Q.w (m,σ.val) (Q.eta (k,τ.val)) =
      P.w (m,φ) (P.eta (k,φ)) := by
  have hp : Associated (∏ τ : fiber ι φ, Q.eta (k,τ.val)) (A.factor k φ) := by
    simpa only [Finset.prod_coe_sort (fiber ι φ) (fun τ => Q.eta (k,τ))] using
      A.associated_factor hF k φ
  obtain ⟨u,hu⟩ := hp
  have hn (τ : fiber ι φ) (_ : τ ∈ univ) : Q.ev (m,σ.val) (Q.eta (k,τ.val)) ≠ 0 :=
    Q.ev_eta_ne (fun h => hm.ne' (congrArg Prod.fst h))
  rw [← Q.w_prod _ (fun τ : fiber ι φ => Q.eta (k,τ.val)) _ hn]
  have he := congrArg (Q.ev (m,σ.val)) hu
  rw [map_mul,Along.factor,A.ev,mem_fiber.mp σ.property] at he
  rw [Prism.w,Prism.w,← he,norm_mul,norm_unit,mul_one]

variable [Algebra F E] [FiniteDimensional F E]

theorem cross_all (A : Along (algebraMap F E) P Q) (hF : finrank ℚ F = 2)
    (φ : F →+* ℂ_[p]) {m k : ℕ} (hm : k < m) :
    (∑ σ : fiber (algebraMap F E) φ, ∑ τ : fiber (algebraMap F E) φ,
      Q.w (m,σ.val) (Q.eta (k,τ.val))) =
      finrank F E * P.w (m,φ) (P.eta (k,φ)) := by
  simp_rw [cross_one A hF _ hm]
  rw [sum_const,card_univ,Fintype.card_coe,fiber_card,nsmul_eq_mul]


def crossIntegral (Q : Prism p E) (φ : F →+* ℂ_[p]) :=
  ∑ j ∈ range 3, ∑ s ∈ range 4,
    (if j+1 ≤ s then
      ∑ σ : fiber (algebraMap F E) φ, ∑ τ : fiber (algebraMap F E) φ,
        Q.w (s,σ.val) (Q.eta (s-(j+1),τ.val))
    else 0) * Mixed.slotProduct p.val s (j+1)

theorem cross_integral (A : Along (algebraMap F E) P Q) (hF : finrank ℚ F = 2)
    (φ : F →+* ℂ_[p]) {r : 𝓞 F} (hr : r^2 = 3) :
    crossIntegral Q φ ≤ finrank F E * Mixed.contact p.val := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Mixed.prismContact_le P φ r hr) (Nat.cast_nonneg _))
  apply le_of_eq
  unfold crossIntegral Mixed.prismContact
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold Mixed.slotWeight
  split
  · rw [cross_all A hF φ (by omega : s-(j+1) < s),mul_assoc]
  · ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.cross_integral
