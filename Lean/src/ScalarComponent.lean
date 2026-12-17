import ScalarEnergy
import Mathlib.Algebra.Order.Chebyshev

/- The last quotient of §9.6. At every positive level at most one
component is active. Summation is an isometry at that level. Keep all
but one original coordinate for the zero-order kernel blocks. -/
namespace Erdos137.Scalar.Component
open Module Submodule LinearMap Finset
noncomputable section
variable {K V M : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype M]

def total : (M → V) →ₗ[K] V := ∑ i, LinearMap.proj i

theorem total_apply (x : M → V) : total (K := K) x = ∑ i, x i := by
  simp [total,LinearMap.sum_apply]

variable [DecidableEq M]

def collect (m : M) : (M → V) →ₗ[K] (M → V) :=
  LinearMap.pi (fun i => if i = m then total else LinearMap.proj i)

theorem collect_apply (m : M) (x : M → V) (i : M) :
    collect (K := K) m x i = if i=m then ∑ j, x j else x i := by
  by_cases h : i=m <;> simp [collect,h,total_apply]

theorem collect_injective (m : M) : Function.Injective (collect (K := K) (V := V) m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i : M) : (if i = m then ∑ j, x j else x i) = 0 := by
    rw [← collect_apply (K := K),hx]; rfl
  have hz (i : M) (hi : i ≠ m) : x i = 0 := by simpa [hi] using h i
  funext i
  by_cases he : i = m
  · subst i
    have he : (∑ j, x j) = 0 := by simpa using h m
    rw [sum_eq_single m (fun j _ hj => hz j hj) (by simp)] at he
    exact he
  · exact hz i he

theorem collect_bijective [FiniteDimensional K V] (m : M) :
    Function.Bijective (collect (K := K) (V := V) m) := by
  exact ⟨collect_injective m,LinearMap.injective_iff_surjective.mp (collect_injective m)⟩

omit [DecidableEq M] in
theorem active_sum (L : M → Submodule K V) (m : M) (h : ∀ i, i ≠ m → L i = ⊥)
    (x : M → V) (hx : x ∈ Submodule.pi Set.univ L) :
    total (K := K) x = x m := by
  rw [total_apply,sum_eq_single m]
  · intro i _ hi
    have hm : x i ∈ L i := hx i (Set.mem_univ _)
    rwa [h i hi,Submodule.mem_bot] at hm
  · simp

theorem quotient (L : M → Submodule K V) (m : M) (h : ∀ i, i ≠ m → L i = ⊥) :
    (Submodule.pi Set.univ L).map (total (K := K)) = L m ∧
    Submodule.pi Set.univ L ⊓ ker (total (K := K)) = ⊥ := by
  constructor
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [active_sum L m h x hx]
      exact hx m (Set.mem_univ _)
    · intro hy
      let x := fun i => if i=m then y else 0
      have hx : x ∈ Submodule.pi Set.univ L := by
        intro i _
        by_cases he : i=m
        · simpa [he,x] using hy
        · simp [x,he]
      exact ⟨x,hx,by rw [active_sum L m h x hx]; simp [x]⟩
  · apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext i
    by_cases he : i=m
    · subst i
      simpa [active_sum L m h x hx.1] using (show total (K := K) x = 0 from hx.2)
    · have hz : x i ∈ L i := hx.1 i (Set.mem_univ _)
      rw [h i he,Submodule.mem_bot] at hz
      exact hz

variable {W : Type} [NormedAddCommGroup W]

omit [DecidableEq M] in
theorem isometry (φ : V →+ W) (L : M → Submodule K V)
    (m : M) (h : ∀ i, i ≠ m → L i = ⊥)
    (x : M → V) (hx : x ∈ Submodule.pi Set.univ L) :
    ‖φ (total (K := K) x)‖^2 = ∑ i, ‖φ (x i)‖^2 := by
  rw [active_sum L m h x hx,sum_eq_single m]
  · intro i _ hi
    have hz : x i ∈ L i := hx i (Set.mem_univ _)
    rw [h i hi,Submodule.mem_bot] at hz
    simp [hz]
  · simp

theorem norm_bound (φ : V →+ W) (m : M) (x : M → V) :
    (∑ i, ‖φ (collect (K := K) m x i)‖^2) ≤
      (1+(Fintype.card M:ℝ))*(∑ i, ‖φ (x i)‖^2) := by
  have hs : ‖φ (∑ j, x j)‖^2 ≤ (Fintype.card M:ℝ)*(∑ i, ‖φ (x i)‖^2) := by
    rw [map_sum]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖φ (x i)‖))
  calc
    _ ≤ ∑ i, (‖φ (x i)‖^2 + if i = m then ‖φ (∑ j, x j)‖^2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [collect_apply]
      split <;> simp
    _ ≤ _ := by rw [sum_add_distrib,add_mul,one_mul]; simpa using hs

end
end Erdos137.Scalar.Component
