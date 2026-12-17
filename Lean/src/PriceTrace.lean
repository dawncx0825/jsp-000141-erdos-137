import PriceEqual
import PriceBridge
import PriceArch

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open Erdos364.Stability Erdos137.Relative OAI.NumberTheory.Transcendence.Arith
open scoped Classical ComplexConjugate BigOperators
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)

def ramSet (E : Type) [Field E] [NumberField E] (M : ℕ) :=
  above E M ∪ (range ((discr E).natAbs+1)).biUnion (above E)

def galDiag (a X : ℝ) (S T : Actual E) :=
  ∑ v ∈ ramSet E M, measure v * localDiag hζ a X S T v

theorem localDiag_zero (a X : ℝ) (S T : Actual E) (v : FinitePlace E) (hv : v ∉ ramSet E M) :
    localDiag hζ a X S T v = 0 := by
  have hp := prime_prime v
  let _ : NeZero (prime v) := ⟨hp.ne_zero⟩
  have ht : (discr E).natAbs < prime v := by
    by_contra! h
    exact hv (mem_union_right _ (mem_biUnion.mpr ⟨prime v,mem_range.mpr (by omega),prime_above v⟩))
  let _ := lies_above hp (prime_above v)
  have hc := (inertia_card hp (place v).asIdeal).trans
    (Up.good_large E hp ht _ inferInstance inferInstance)
  rw [Nat.card_eq_fintype_card] at hc
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hs : ∀ σ : inertia (place v).asIdeal, σ.val = 1 :=
    fun σ => congrArg Subtype.val (Subsingleton.elim σ 1)
  simp [localDiag,equal,hs]

include hm hg hu ha hx in
theorem galDiag_project (F : Rows) (T : Actual E) :
    galDiag hζ a X (lift hζ F) T =
      size hζ * ∑ j ∈ tags M, diagRow a X M (vals (project hζ T)) (vals F) j := by
  simp only [galDiag,localDiag_project hζ hm hg hu ha hx,mul_ite,mul_zero,← sum_filter]
  have he : (ramSet E M).filter (fun v => v ∈ above E M) = above E M := by
    ext v
    simp [ramSet]
  rw [he,← sum_mul,mass_above E hm,one_mul]
  rfl

def conjAt (φ : E →+* ℂ) := (selected_conjugation ℚ φ).choose

theorem conjAt_spec (φ : E →+* ℂ) : ComplexEmbedding.IsConj φ (conjAt φ) :=
  (selected_conjugation ℚ φ).choose_spec.1

def meanArch (a X : ℝ) (S T : Actual E) :=
  𝔼 φ : E →+* ℂ, galArch (conjAt φ) a X S T

include hm in
theorem meanArch_project (a X : ℝ) (F : Rows) (T : Actual E) :
    meanArch a X (lift hζ F) T = size hζ * archForm M a X F (project hζ T) := by
  simp only [meanArch,galArch_project hζ hm (conjAt_spec _),expect_const univ_nonempty]

theorem meanArch_pieces [IsTotallyComplex E] (J : Joint.Pieces E) {κ : ℝ} (hk : 0 < κ)
    (hf : Fits J κ a X) :
    meanArch a X (bundle J hk (fun _ => 1)) (bundle J hk (fun _ => 1)) / 2 =
      J.arch κ - archConstant * J.width κ / 2 := by
  simp only [meanArch,galArch_bundle J hk hf _ _ (conjAt_spec _),one_mul]
  apply pieces_price J hk
  intro φ
  by_contra! h
  exact IsTotallyComplex.complexEmbedding_not_isReal φ
    (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => (h x).symm))

theorem meanArch_comm (a X : ℝ) (S T : Actual E) :
    meanArch a X S T = meanArch a X T S := by
  apply expect_congr rfl
  intro φ _
  have hc (g : Gal(E/ℚ)) : conjAt φ * (conjAt φ * g) = g :=
    AlgEquiv.ext fun x => ComplexEmbedding.isConj_apply_apply (conjAt_spec φ) (g x)
  rw [galArch,galArch,sum_add_distrib,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun g _ => same_comm _ _ _ _
  · conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (conjAt φ))]
    simp only [Equiv.coe_mulLeft,hc]
    exact sum_congr rfl fun g _ => opp_comm _ _ _ _

end
end Erdos137.Price
#print axioms Erdos137.Price.galDiag_project
#print axioms Erdos137.Price.meanArch_pieces
