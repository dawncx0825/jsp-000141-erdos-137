import ScalarDevice

/- The Euclidean operator norm of each of the two exchange maps is at
most two. The same bound applies simultaneously to all pulled-back
norms on the underlying K-vector space. -/
namespace Erdos137.Scalar
open Module LinearMap
noncomputable section

structure Energy (V : Type) [AddCommGroup V] where
  e : V → ℝ
  nonneg : ∀ v, 0 ≤ e v
  add : ∀ x y, e (x+y) ≤ 2*(e x+e y)
  sub : ∀ x y, e (x+ -y) ≤ 2*(e x+e y)

def squaredEnergy {U W : Type} [AddCommGroup U] [NormedAddCommGroup W]
    (φ : U →+ W) : Energy U where
  e x := ‖φ x‖^2
  nonneg _ := sq_nonneg _
  add x y := by
    rw [map_add]
    nlinarith [norm_nonneg (φ x + φ y),norm_add_le (φ x) (φ y),sq_nonneg (‖φ x‖-‖φ y‖)]
  sub x y := by
    rw [← sub_eq_add_neg,map_sub]
    nlinarith [norm_nonneg (φ x - φ y),norm_sub_le (φ x) (φ y),sq_nonneg (‖φ x‖-‖φ y‖)]

namespace Chain
variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

def work (e : Energy V) (fs : List (U →ₗ[K] V)) (x : U) :=
  (fs.map (fun f => e.e (f x))).sum

theorem work_nonneg (e : Energy V) (fs : List (U →ₗ[K] V)) (x : U) : 0 ≤ work e fs x := by
  induction fs with
  | nil => simp [work]
  | cons f fs ih => exact add_nonneg (e.nonneg (f x)) ih

theorem work_append (e : Energy V) (fs gs : List (U →ₗ[K] V)) (x : U) :
    work e (fs ++ gs) x = work e fs x + work e gs x := by
  simp [work]

theorem work_cons (e : Energy V) (f : U →ₗ[K] V) (fs : List (U →ₗ[K] V)) (x : U) :
    work e (f :: fs) x = e.e (f x) + work e fs x := rfl

theorem work_carry (e : Energy V) (fs : List (U →ₗ[K] V)) (x : U) (y : V) :
    work e (carry fs) (x,y) = work e fs x := by
  simp [work,carry,Function.comp_def]

theorem work_nil (e : Energy V) (x : U) : work (K := K) e [] x = 0 := rfl

theorem raise_norm (e : Energy V) (fs gs : List (U →ₗ[K] V)) (f : U →ₗ[K] V)
    (x : U) (y : V) :
    work e (carry fs ++ (f.coprod LinearMap.id) :: snd K U V :: carry gs) (x,y) ≤
      4*(work e (fs ++ f :: gs) x + e.e y) := by
  simp only [work_append,work_cons,work_carry,coprod_apply,id_apply,snd_apply]
  linarith only [e.add (f x) y,e.nonneg y,e.nonneg (f x),
    work_nonneg e fs x,work_nonneg e gs x]

theorem lower_norm (e : Energy V) (fs gs : List (U →ₗ[K] V)) (f : U →ₗ[K] V)
    (x : U) (y : V) :
    work e ((carry fs ++ [f.coprod (-LinearMap.id)]) ++
      f.comp (fst K U V) :: carry gs) (x,y) ≤
      4*(work e (fs ++ f :: gs) x + e.e y) := by
  simp only [work_append,work_cons,work_nil,work_carry,coprod_apply,id_apply,
    comp_apply,fst_apply,LinearMap.neg_apply]
  linarith only [e.sub (f x) y,e.nonneg y,e.nonneg (f x),
    work_nonneg e fs x,work_nonneg e gs x]

end Chain
end
end Erdos137.Scalar
