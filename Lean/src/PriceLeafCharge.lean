import PriceLeafRead
import PriceLogMarks
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Up
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {X : ℝ} (v : FinPlace E) (P : Prism v.resPrime E)
  (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}
  (hp : ∀ z ∈ anchors a r v.resPrime.val, 1 ≤ z → z < v.resPrime.val → z ∈ m.s)
  (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))
  (hb : ∀ σ u, 0 < u → (V σ).eval u = 0 ∨ (V σ).eval u = 1)

omit [IsGalois ℚ E] in
include hb in
theorem leaf_nat (σ : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) :
    (cutVal X σ u V : ℝ) = observe X V σ u := by
  by_cases h : u < X <;> rcases hb σ u hu with he|he <;> simp [cutVal,observe,he,h]

omit [IsGalois ℚ E] in
include hb in
theorem leaf_one {y : ℝ} (hy : 0 < y) (j : Branch E r) (hj : j ∈ activeSet (marks v r X y V)) :
    marks v r X y V j = 1 := by
  have hh := (mem_filter.mp hj).2
  have hp := (prime_gt v.resPrime).trans' zero_lt_one
  have h₀ : 0 < (v.resPrime.val:ℝ)^j.1.val/y := by positivity
  rcases hb j.2 _ h₀ with he|he <;> simp only [marks,cutVal,observe,he] at hh ⊢ <;>
    split_ifs at * <;> simp_all

omit [IsGalois ℚ E] in
include hb in
theorem leaf_mass {y : ℝ} (hy : 0 < y) :
    massOrder (activeSet (marks v r X y V)) (fun _ => 1) =
      ∑ j, (marks v r X y V j:ℝ) := by
  rw [← count_active]
  exact sum_congr rfl fun j hj => congrArg Nat.cast (leaf_one v V hb hy j hj).symm

include hb hm hg hu in
theorem leaf_pairs {y : ℝ} (hy : 0 < y) :
    pairs P (activeSet (marks v r X y V)) (realSlot v) (fun _ => 1) = chargeAt hζ X V v r y := by
  have he : kernel hζ v (D:=r) = (fun i j => P.w (realSlot v i) (P.eta (realSlot v j))) :=
    funext fun i => funext fun j => kernel_eq hζ hm hg hu v P i j
  trans pairs P (activeSet (marks v r X y V)) (realSlot v) (marks v r X y V)
  · rw [pairs,pairs]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [interaction,leaf_one v V hb hy i hi,leaf_one v V hb hy j hj]
  rw [active_pairs,chargeAt,he]
  rfl

include hb hp hk ht in
theorem mesh_charge (hz : ∀ σ u, 0 < u → u < 1 → (V σ).eval u = 0)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r) :
    (∑ l, (m.band l).width * chargeAt hζ X V v r (τ l)) = atPlace hζ 1 X V v.mathlib := by
  have hx : 1 ≤ X := (a.lt _ a.start).le.trans (a.top _ a.start)
  refine mesh_eval m (cut_price hζ v V hx hz hd (leaf_nat V hb)) _ fun l y hy => ?_
  change Scalar.contact _ (fun j => (marks v r X y V j:ℝ)) =
    Scalar.contact _ (fun j => (marks v r X (τ l) V j:ℝ))
  rw [marks_eq_tag v a m hp V hk τ ht l hy]
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_pairs
#print axioms Erdos137.Price.mesh_charge
