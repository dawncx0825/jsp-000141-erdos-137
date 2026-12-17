import PriceLink
import PriceLinear
import GeomWedge

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open Erdos364.Stability Erdos137.Relative OAI.NumberTheory.Transcendence.Arith
open scoped Classical ArithmeticFunction
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M p : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)

omit [IsGalois ℚ E] in
theorem mass_above (E : Type) [Field E] [NumberField E] (hp : p.Prime) :
    ∑ v ∈ above E p, measure v = 1 := by
  apply mul_right_cancel₀ (log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne'
  rw [sum_mul,one_mul]
  conv_rhs => rw [← sum_ell E hp]
  apply sum_congr rfl
  intro v hv
  have he := prime_unique (prime_prime v) hp (prime_above _) hv
  rw [← he,ell_measure]

omit [IsGalois ℚ E] in
theorem lies_above (hp : p.Prime) {v : FinitePlace E} (hv : v ∈ above E p) :
    (place v).asIdeal.LiesOver (Ideal.span {(p:ℤ)}) := by
  rw [← prime_unique (prime_prime v) hp (prime_above _) hv]
  exact ⟨(place v).under_int.symm⟩

omit [IsGalois ℚ E] in
theorem finite_at (v : FinitePlace E) : Finite (𝓞 E ⧸ (place v).asIdeal) := by
  apply Nat.finite_of_card_ne_zero
  change Ideal.absNorm _ ≠ 0
  rw [(place v).absNorm_eq]
  exact pow_ne_zero _ (place v).resPrime.property.ne_zero

def localEdge (a X : ℝ) (S T : Actual E) (n : ℕ) (v : FinitePlace E) :=
  let _ := finite_at v
  oriented (place v).asIdeal (n.factorization n.minFac)
    (fun g t => contact a X (T t).eval (S g).eval n)

def galEdge (a X : ℝ) (S T : Actual E) (n : ℕ) :=
  ∑ v ∈ above E n.minFac, measure v * localEdge a X S T n v

def galDirected (a X : ℝ) (S T : Actual E) :=
  ∑ n ∈ nset a X, Λ n * galEdge a X S T n

include hm hg hu ha hx in
theorem edge_project (F : Rows) (T : Actual E) {k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    galEdge a X (lift hζ F) T (p^k) = size hζ * linked a X M (p^k) (link M (p^k)) (project hζ T) F ∧
    galEdge a X T (lift hζ F) (p^k) = size hζ * linked a X M (p^k) (link M (p^k)) F (project hζ T) := by
  simp only [galEdge,hp.pow_minFac hk.ne']
  have h (v : FinitePlace E) (hv : v ∈ above E p) :
      localEdge a X (lift hζ F) T (p^k) v =
        size hζ * linked a X M (p^k) (link M (p^k)) (project hζ T) F ∧
      localEdge a X T (lift hζ F) (p^k) v =
        size hζ * linked a X M (p^k) (link M (p^k)) F (project hζ T) := by
    let _ := finite_at v
    let _ := lies_above hp hv
    simp only [localEdge,hp.pow_minFac hk.ne',Nat.factorization_pow_self hp]
    exact ⟨(oriented_left hζ hm (place v).asIdeal hg hu hp hk
        (fun i g => contact a X (T g).eval (F i).eval (p^k))).trans
        (linked_left hζ hm ha hx _ _ F T),
      (oriented_right hζ hm (place v).asIdeal hg hu hp hk
        (fun g j => contact a X (F j).eval (T g).eval (p^k))).trans
        (linked_right hζ hm ha hx _ _ F T)⟩
  constructor
  · conv_rhs => rw [← one_mul (size hζ * _),← mass_above E hp,sum_mul]
    exact sum_congr rfl fun v hv => congrArg (measure v * ·) (h v hv).1
  · conv_rhs => rw [← one_mul (size hζ * _),← mass_above E hp,sum_mul]
    exact sum_congr rfl fun v hv => congrArg (measure v * ·) (h v hv).2

theorem directed_eq (M : ℕ) (a X : ℝ) (H F : Rows) :
    directed a X M (vals H) (vals F) =
    ∑ n ∈ nset a X, Λ n * linked a X M n (link M n) H F := by
  unfold directed downRow
  rw [sum_comm]
  simp only [linked,vals,mul_sum,mul_assoc]

include hm hg hu ha hx in
theorem directed_project (F : Rows) (T : Actual E) :
    galDirected a X (lift hζ F) T =
      size hζ * directed a X M (vals (project hζ T)) (vals F) ∧
    galDirected a X T (lift hζ F) =
      size hζ * directed a X M (vals F) (vals (project hζ T)) := by
  rw [galDirected,galDirected,directed_eq,directed_eq,mul_sum,mul_sum]
  constructor <;> refine sum_congr rfl fun n _ => ?_
  all_goals
    by_cases hn : Λ n = 0
    · simp [hn]
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
    have hh := edge_project hζ hm hg hu ha hx F T hp hk
    first | rw [hh.1,mul_left_comm] | rw [hh.2,mul_left_comm]

end
end Erdos137.Price
#print axioms Erdos137.Price.directed_project
