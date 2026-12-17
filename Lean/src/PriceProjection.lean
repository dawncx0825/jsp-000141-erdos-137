import PriceTags

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)

abbrev Actual (E : Type) [Field E] [NumberField E] := Gal(E/ℚ) → JumpTest

include hm in
theorem regroup (f : Gal(E/ℚ) → ℝ) :
    (∑ g, f g) = ∑ j ∈ tags M, ∑ g ∈ fiber hζ j, f g := by
  symm
  exact sum_fiberwise_of_maps_to (g:=expo hζ) (fun g _ => (tag hζ hm g).property) f

include hm in
theorem collapse [IsGalois ℚ E] (f : ℕ → ℝ) :
    (∑ g, f (expo hζ g)) = size hζ * ∑ j ∈ tags M, f j := by
  rw [regroup hζ hm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← fiber_card hζ hm hj,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun g hg => congrArg f (mem_filter.mp hg).2

include hm in
theorem degree [IsGalois ℚ E] :
    (Fintype.card Gal(E/ℚ):ℝ) = size hζ * (tags M).card := by
  simpa using collapse hζ hm (fun _ => 1)

def galArch (c : Gal(E/ℚ)) (a X : ℝ) (S T : Actual E) :=
  ∑ g, (kernel a X sameEnd (S g) (T g) + kernel a X oppEnd (S (c*g)) (T g))

include hm in
theorem galArch_project {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (a X : ℝ) (F : Rows) (T : Actual E) :
    galArch c a X (lift hζ F) T = size hζ * archForm M a X F (project hζ T) := by
  rw [galArch,regroup hζ hm,archForm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [same_comm a X (F j),opp_comm a X (F (mirror M j))]
  simp only [kernel,project,JumpTest.scale_ends,JumpTest.sum_ends]
  rw [mul_add,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (fiber_pos hζ hm).ne',
    one_mul,one_mul,← sum_add_distrib]
  refine sum_congr rfl fun g hg => ?_
  have he := (mem_filter.mp hg).2
  have ht : expo hζ (c*g) = mirror M j := by
    rw [flip hζ hm.one_lt hc,he,mirror,ite_eq_right hm.ne_one]
  change kernel a X sameEnd (F (expo hζ g)) (T g) + kernel a X oppEnd (F (expo hζ (c*g))) (T g) = _
  rw [he,ht,same_comm,opp_comm]
  rfl

include hm in
theorem galArch_lifts [IsGalois ℚ E] {φ : E →+* ℂ} {c : Gal(E/ℚ)}
    (hc : ComplexEmbedding.IsConj φ c) (a X : ℝ) (F G : Rows) :
    galArch c a X (lift hζ F) (lift hζ G) = size hζ * archForm M a X F G := by
  rw [galArch,archForm,← collapse hζ hm]
  refine sum_congr rfl fun g _ => ?_
  unfold lift mirror
  rw [flip hζ hm.one_lt hc,ite_eq_right hm.ne_one]

end
end Erdos137.Price
#print axioms Erdos137.Price.galArch_project
#print axioms Erdos137.Price.galArch_lifts
