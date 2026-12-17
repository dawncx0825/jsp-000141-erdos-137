import UpMarkStable
namespace Erdos137.Up.StableBase
open NumberField Module Finset Real Erdos137.Relative
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) [Field E] [NumberField E] (j : K →+* E)

def mass (a : ℕ) (v : FinitePlace K) :=
  measure v * (Mixed.weight (prime v) (a.factorization (prime v))*log (prime v))

include h in
theorem flag_half (k : Fin 12) :
    (∑ w ∈ represented E a with i (belowPlace j w) = k, mass a w) < Mixed.totalWeight a / 2 := by
  obtain ⟨hw,hst⟩ := h.concentration
  have hs := hst k
  rw [Mixed.Frame.sum_w] at hs
  have hp : (∑ v ∈ represented K a with i v = k, mass a v) < Mixed.totalWeight a / 2 := by
    rw [← slot_filter K a (fun v => i v = k) (mass a)]
    exact hs
  refine lt_of_eq_of_lt ?_ hp
  rw [sum_filter,sum_filter]
  have he := pull_sum j a (fun v => if i v = k then
    Mixed.weight (prime v) (a.factorization (prime v))*log (prime v) else 0)
  simpa only [mass,below_prime,mul_ite,mul_zero] using he

include h in
theorem stable_above :
    ∃ hw : WedgeBound a (i ∘ belowPlace j), (realFrame (i ∘ belowPlace j) hw).Stable := by
  obtain ⟨hw,_⟩ := h.concentration
  refine ⟨pull_wedge j i hw,fun k => ?_⟩
  rw [Mixed.Frame.sum_w]
  have hp := h.flag_half j k
  rw [← slot_filter E a (fun w => i (belowPlace j w) = k) (mass a)] at hp
  exact hp

end
end Erdos137.Up.StableBase
#print axioms Erdos137.Up.StableBase.stable_above
