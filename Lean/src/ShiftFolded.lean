import ShiftLiftBook
import PriceTags

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar.Sink Finset Pair NumberField
open scoped Classical
noncomputable section
variable {X M : ℕ} {I : Type}

lemma fixed_formula (v : Cell X → ℝ) (a Y : ℝ) (f : ℝ → ℝ) :
    (fixed v).ends a Y f = ∑ z : Bool × Cell X,
      if point z ≤ Y then coeff v z * (f (max a (point z))⁻¹ - f Y⁻¹) else 0 :=
  ((fixed v).ends_hasSum a Y f).unique (hasSum_fintype (fun z : Bool × Cell X =>
    if point z ≤ Y then coeff v z * (f (max a (point z))⁻¹ - f Y⁻¹) else 0))

def mean (s : Finset I) (c : ℝ) (V : I → Cell X → ℝ) (z : Cell X) :=
  c * ∑ i ∈ s, V i z

lemma mean_coeff (s : Finset I) (c : ℝ) (V : I → Cell X → ℝ) (z : Bool × Cell X) :
    coeff (mean s c V) z = c * ∑ i ∈ s, coeff (V i) z := by
  cases z with
  | mk b z => cases b <;> simp [coeff,mean]

lemma mean_eval (s : Finset I) (c : ℝ) (V : I → Cell X → ℝ) (u : ℝ) :
    (fixed (mean s c V)).eval u = c * ∑ i ∈ s, (fixed (V i)).eval u := by
  simp only [fixed,JumpTest.ofFinite_eval,mean_coeff]
  rw [sum_comm (s := s),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : point z ≤ u <;> simp [h]

lemma mean_ends (s : Finset I) (c : ℝ) (V : I → Cell X → ℝ) (a Y : ℝ) (f : ℝ → ℝ) :
    (fixed (mean s c V)).ends a Y f = c * ∑ i ∈ s, (fixed (V i)).ends a Y f := by
  simp only [fixed_formula,mean_coeff]
  rw [sum_comm (s := s),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : point z ≤ Y <;> simp [h,sum_mul,mul_assoc]

variable {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

def folded (V : Gal(E/ℚ) → Cell X → ℝ) (j : ℕ) :=
  mean (Price.fiber hζ j) (Price.size hζ)⁻¹ V

theorem folded_pair (V : Gal(E/ℚ) → Cell X → ℝ) (F : Rows) {Y : ℝ} (hy : 1 ≤ Y) :
    normPair M Y F (fun j => fixed (folded hζ V j)) =
      normPair M Y F (Price.project hζ (fun g => fixed (V g))) := by
  have he : Expansion (univ : Finset Unit) (fun _ => 1) (fun j => fixed (folded hζ V j))
      (fun _ => Price.project hζ (fun g => fixed (V g))) := by
    constructor <;> simp [folded,mean_eval,mean_ends,Price.project]
  rw [normPair,normPair,bilin_comm,he.linear M one_pos hy]
  simp [bilin_comm M 1 Y F]

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.folded_pair
