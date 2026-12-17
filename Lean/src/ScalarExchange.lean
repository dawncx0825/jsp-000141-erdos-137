import ScalarFiltration
import Mathlib.LinearAlgebra.Prod

/- Common subspace and quotient operations for S §§9.4 and 9.6.
Swapping the two spaces and replacing f by -π gives the decrease. -/
namespace Erdos137.Scalar
open Module Submodule
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def attach (f : W →ₗ[K] V) : W →ₗ[K] V × W := (-f).prod LinearMap.id
def merge (f : W →ₗ[K] V) : V × W →ₗ[K] V := LinearMap.id.coprod f

theorem exchange_exact (f : W →ₗ[K] V) :
    Function.Injective (attach f) ∧ Function.Surjective (merge f) ∧
      LinearMap.range (attach f) = LinearMap.ker (merge f) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h,fun x => ⟨(x,0),by simp [merge]⟩,?_⟩
  ext ⟨x,y⟩
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨z,hz⟩
    rw [← hz]
    simp [merge,attach]
  · intro hh
    change x+f y = 0 at hh
    exact ⟨y,Prod.ext (eq_neg_of_add_eq_zero_left hh).symm rfl⟩

theorem exchange_levels (f : W →ₗ[K] V) (L : Submodule K V) (M : Submodule K W) :
    (L.prod M).comap (attach f) = L.comap f ⊓ M ∧
    (L.prod M).map (merge f) = L ⊔ M.map f := by
  constructor
  · ext x
    change (-f x ∈ L ∧ x ∈ M) ↔ (f x ∈ L ∧ x ∈ M)
    simp
  · rw [merge,LinearMap.coprod_map_prod,map_id]

/-- At other pieces the auxiliary order is below the smallest old
order for increases, or above the largest old order for decreases. -/
theorem exchange_outside (f : W →ₗ[K] V) (L : Submodule K V) (M : Submodule K W)
    (h : L = ⊤ ∨ M = ⊥) :
    (L.prod M).comap (attach f) = M ∧ (L.prod M).map (merge f) = L := by
  rw [(exchange_levels f L M).1,(exchange_levels f L M).2]
  rcases h with h|h <;> simp [h]

variable (K) (I : Type*)

def level (q : I → ℕ) (m : ℕ) : Submodule K (I → K) where
  carrier := {v | ∀ i, q i < m → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := fun c _ hx i hi => by rw [Pi.smul_apply,hx i hi,smul_zero]

variable {I}

theorem level_inf (q p : I → ℕ) (m : ℕ) :
    level K I q m ⊓ level K I p m = level K I (fun i => min (q i) (p i)) m := by
  ext v
  constructor
  · intro hv i hi
    rcases min_lt_iff.mp hi with h|h
    · exact hv.1 i h
    · exact hv.2 i h
  · intro hv
    exact ⟨fun i hi => hv i (min_lt_iff.mpr (.inl hi)),
      fun i hi => hv i (min_lt_iff.mpr (.inr hi))⟩

theorem level_sup (q p : I → ℕ) (m : ℕ) :
    level K I q m ⊔ level K I p m = level K I (fun i => max (q i) (p i)) m := by
  apply le_antisymm
  · exact sup_le (fun _ hx i hi => hx i (max_lt_iff.mp hi).1)
      (fun _ hx i hi => hx i (max_lt_iff.mp hi).2)
  · intro v hv
    let y := fun i => if q i < m then (0:K) else v i
    have hy : y ∈ level K I q m := fun i hi => by simp [y,hi]
    have hz : v-y ∈ level K I p m := by
      intro i hi
      by_cases h : q i < m
      · simp [y,h,hv i (max_lt_iff.mpr ⟨h,hi⟩)]
      · simp [y,h]
    exact sub_add_cancel v y ▸ (level K I q m ⊔ level K I p m).add_mem
      (mem_sup_right hz) (mem_sup_left hy)

theorem exchange_class (q p : I → ℕ) (m : ℕ) :
    let L := (level K I q m).prod (level K I p m)
    L.comap (attach LinearMap.id) = level K I (fun i => min (q i) (p i)) m ∧
      L.map (merge LinearMap.id) = level K I (fun i => max (q i) (p i)) m := by
  simpa only [map_id,comap_id,level_inf,level_sup] using
    exchange_levels LinearMap.id (level K I q m) (level K I p m)

end
end Erdos137.Scalar
