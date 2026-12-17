import UpFormControl

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (rowHeight rowHeight_nonneg Row Box logBand finitePart finitePart_mean)
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  (f : I → Row K →ₗ[K] K) (S : Finset (FinPlace K))

def weighted (r : FinPlace K → ℝ) := ∑ v ∈ S, v.place.weight * r v

def coversRow (x : Row K) (r : FinPlace K → ℝ) :=
  ∀ v : FinPlace K, log (Gauge.sup v.place x) ≤ finitePart S r v.place ∨
    ∃ i, f i x ≠ 0 ∧ log (v.abv (f i x)) ≤ finitePart S r v.place

theorem control_finite :
    ∃ C : ℝ, ∀ (x : Row K), x ≠ 0 → ∀ (d : ℝ),
      (∀ v : InfinitePlace K, ∀ i, v (x i) ≤ exp (-d)) →
      ∀ (S : Finset (FinPlace K)) (r : FinPlace K → ℝ), coversRow f S x r →
      d - weighted S r ≤ Fintype.card I * rowHeight x + C := by
  obtain ⟨C,h⟩ := form_control f
  refine ⟨C,?_⟩
  intro x hx d hsmall s r hr
  rw [show d - weighted s r = -(-d + weighted s r) by ring]
  refine h x _ ((hasMean_arch _).add (finitePart_mean s r)) ?_
  rintro (v|v)
  · left
    simp only [arch,isArch_place,Place.isInf_inf,ite_true,finitePart,add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx)).mpr (sup_le (exp_pos _).le (hsmall v))
  · rw [arch_eq_zero (by simp),zero_add]
    exact hr v

theorem upper_finite (x : Row K) (hx : x ≠ 0) (d : ℝ)
    (hsmall : ∀ v : InfinitePlace K, ∀ i, v (x i) ≤ exp (-d))
    (r : FinPlace K → ℝ) (hr : ∀ v : FinPlace K, log (Gauge.sup v.place x) ≤ finitePart S r v.place) :
    rowHeight x ≤ -d + weighted S r := by
  refine (good_sup.hasMean_height x).le ((hasMean_arch _).add (finitePart_mean S r)) ?_
  rintro (v|v)
  · simp only [arch,isArch_place,Place.isInf_inf,ite_true,finitePart,add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx)).mpr (sup_le (exp_pos _).le (hsmall v))
  · rw [arch_eq_zero (by simp),zero_add]
    exact hr v

end
end Erdos137.Up
#print axioms Erdos137.Up.control_finite
#print axioms Erdos137.Up.upper_finite
