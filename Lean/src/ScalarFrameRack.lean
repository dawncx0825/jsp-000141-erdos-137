import ScalarBasisBound
import ScalarDirect

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section

variable {E I : Type} [Field E] {d n m : ℕ}

def reshape (h : d*n=m) : (Fin m → E) ≃ₗ[E] (Fin d → Fin n → E) where
  toFun x i j := x (Fin.cast h (finProdFinEquiv (i,j)))
  invFun y k := Function.uncurry y (finProdFinEquiv.symm (Fin.cast h.symm k))
  left_inv x := by
    funext i
    change x (Fin.cast h (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast h.symm i)))) = _
    rw [Equiv.apply_symm_apply,Fin.cast_cast,Fin.cast_refl]
    rfl
  right_inv y := by funext i j; simp [Function.uncurry]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reshape_eq (h : d*n=m) (x : Fin m → E) (i : Fin d) (j : Fin n) :
    reshape h x i j = x ⟨i.val*n+j.val,by
      have hl := (finProdFinEquiv (i,j)).isLt
      dsimp [finProdFinEquiv] at hl
      rw [← h,Nat.mul_comm i.val,add_comm]
      exact hl⟩ := by
  change x _ = x _
  congr 1
  ext
  simp [finProdFinEquiv,Nat.mul_comm,add_comm]

theorem reshape_sum (h : d*n=m) (x : Fin m → E) (v : InfinitePlace E) :
    ∑ i, fieldSq v (reshape h x i) = fieldSq v x := by
  let e : Fin d × Fin n ≃ Fin m := finProdFinEquiv.trans (finCongr h)
  have he := Equiv.sum_comp e (fun i => ‖v.embedding (x i)‖^2)
  rw [Fintype.sum_prod_type] at he
  exact he

theorem flatten_sum (h : d*n=m) (x : Fin d → Fin n → E) (v : InfinitePlace E) :
    fieldSq v ((reshape h).symm x) = ∑ i, fieldSq v (x i) := by
  rw [← reshape_sum h,LinearEquiv.apply_symm_apply]

theorem sq_pad (h : d ≤ m) (x : Fin d → E) (v : InfinitePlace E) :
    fieldSq v (fun i : Fin m => if hi : i.val < d then x ⟨i.val,hi⟩ else 0) =
      fieldSq v x := by
  let f := fun i : ℕ => if hi : i < d then ‖v.embedding (x ⟨i,hi⟩)‖^2 else 0
  calc
    _ = ∑ i : Fin m, f i.val := by
      refine sum_congr rfl fun i _ => ?_
      unfold f
      by_cases hi : i.val < d <;> simp [hi]
    _ = ∑ i : Fin d, f i.val := by
      rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
      exact (sum_subset (range_mono h) (fun i _ hi => by
        rw [mem_range] at hi
        simp [f,hi])).symm
    _ = _ := sum_congr rfl fun i _ => by simp [f,i.isLt]

def pad (_h : d ≤ m) : (Fin d → E) →ₗ[E] (Fin m → E) :=
  LinearMap.pi fun i => if hi : i.val < d then LinearMap.proj ⟨i.val,hi⟩ else 0

theorem pad_sum (h : d ≤ m) (x : Fin d → E) (v : InfinitePlace E) :
    fieldSq v (pad h x) = fieldSq v x := by
  convert sq_pad h x v using 2
  ext i
  simp only [pad,LinearMap.pi_apply]
  split <;> rfl

variable [NumberField E] [IsTotallyComplex E] {S C X : Type} {N : ℕ}
    {ts : List (Row E S N)} {T : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}

abbrev Rack (ts : List (Row E S N)) (T : ℕ → Request S C X)
    (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) :=
  ∀ j : Fin ts.length, Aligned (ts.get j)
    (fun i => (T (j.val*(2*N+1)+i.val)).orderAt) B hb

theorem rack (h : Stacked ts T) (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) :
    Nonempty (Rack ts T B hb) :=
  ⟨fun j => Classical.choice (aligned (h.1 j j.isLt) B hb)⟩

variable (R : Rack ts T B hb) (k : ℕ)

def rackMap : (Fin ts.length → Space E N) ≃ₗ[E] (Fin ts.length → Space E N) :=
  LinearEquiv.piCongrRight (fun j => change ((R j).R k) ((R j).det k))

omit [IsTotallyComplex E] in
theorem rack_bounds : ∀ᶠ k in atTop, ∀ v x,
    (∑ j, cost v (B v) (rackMap R k x j)) ≤ 4*(∑ j, fieldSq v (x j)) ∧
    (∑ j, fieldSq v ((rackMap R k).symm x j)) ≤ 4*(∑ j, cost v (B v) (x j)) := by
  filter_upwards [eventually_all.mpr (fun j => (R j).bound)] with l hl
  intro v x
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum fun j _ => (hl j v).1 (x j),sum_le_sum fun j _ => (hl j v).2 (x j)⟩

end
end Erdos137.Scalar.Frame
