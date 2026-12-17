import GeomPull
namespace Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Function
open scoped Classical
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def onInf (f : InfinitePlace K → ℝ) : Place K → ℝ
  | .inf v => f v
  | .fin _ => 0

theorem inf_support (f : InfinitePlace K → ℝ) : HasFiniteSupport (onInf f) := by
  apply (Set.finite_range (Place.inf (K:=K))).subset
  rintro (v|v) hv
  · exact ⟨v,rfl⟩
  exact (hv rfl).elim

theorem inf_weight (f : InfinitePlace K → ℝ) :
    (∑ᶠ v : Place K, v.weight * onInf f v) =
      ∑ v : InfinitePlace K, (Place.inf v).weight * f v := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * onInf f v) :=
    (inf_support f).mul_right (fun v => v.weight)
  rw [Place.finsum_split hf]
  simp [onInf]

theorem inf_comap (j : K →+* L) (f : InfinitePlace K → ℝ) :
    (∑ v : InfinitePlace L, (Place.inf v).weight * f (v.comap j)) =
    ∑ v : InfinitePlace K, (Place.inf v).weight * f v := by
  rw [← inf_weight f,← Place.weighted_comap j (inf_support f)]
  have h : (fun w : Place L => onInf f (w.comap j)) =
      onInf (fun v : InfinitePlace L => f (v.comap j)) := by
    funext w
    cases w <;> rfl
  have h' (w : Place L) := congrFun h w
  simp_rw [h']
  exact (inf_weight _).symm

end
end Erdos137.Up
#print axioms Erdos137.Up.inf_comap
