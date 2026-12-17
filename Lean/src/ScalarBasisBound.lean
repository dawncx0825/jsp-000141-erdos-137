import ScalarNearNorm
import ScalarFrame
import ScalarStack
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos137.Scalar.Frame
open NumberField Filter Topology Finset Matrix Module Sink Setting
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [Fintype I] [DecidableEq I]

def change (R : Matrix I I E) (hd : R.det ≠ 0) : (I → E) ≃ₗ[E] (I → E) where
  toFun x := x ᵥ* R
  invFun x := x ᵥ* R⁻¹
  left_inv x := by dsimp only; rw [vecMul_vecMul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),vecMul_one]
  map_add' x y := add_vecMul _ _ _
  map_smul' r x := smul_vecMul _ _ _

def fieldSq (v : InfinitePlace E) (x : I → E) := ∑ i, ‖v.embedding (x i)‖^2

def normEquiv (B : Matrix I I ℂ) (hb : B.det ≠ 0) : (I → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ I :=
  (change B hb).trans (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm

variable [NumberField E] {n : ℕ}

theorem eval_eq (v : InfinitePlace E) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hb : B.det ≠ 0) (x : Fin (n+1) → E) :
    ‖evaluate v (normEquiv B hb) x‖^2 = cost v B x := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem change_bound (v : InfinitePlace E) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hb : B.det ≠ 0) (R : Matrix (Fin (n+1)) (Fin (n+1)) E) (hd : R.det ≠ 0)
    (u : Fin (n+1) → EuclideanSpace ℂ (Fin (n+1))) (hu : Orthonormal ℂ u)
    (hx : ∀ i, ‖evaluate v (normEquiv B hb) (R i) - u i‖ ≤ 1/(2*Fintype.card (Fin (n+1)))) :
    (∀ x, cost v B (change R hd x) ≤ 4 * fieldSq v x) ∧
    (∀ x, fieldSq v ((change R hd).symm x) ≤ 4 * cost v B x) := by
  have h (c : Fin (n+1) → E) :
      cost v B (change R hd c) ≤ 4 * fieldSq v c ∧
      fieldSq v c ≤ 4 * cost v B (change R hd c) := by
    rw [← eval_eq v B hb,show change R hd c = c ᵥ* R from rfl,vecMul_eq_sum,map_sum]
    simp only [evaluate_smul]
    exact near_bound hu hx (fun i => v.embedding (c i))
  refine ⟨fun x => (h x).1,fun x => ?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using (h ((change R hd).symm x)).2

variable [IsTotallyComplex E] {S : Type} {N : ℕ}
  {L : Row E S N} {f : Fin (2*N+1) → S → ℕ}

abbrev Meter (E : Type) [Field E] (n : ℕ) :=
  InfinitePlace E → Matrix (Fin (n+1)) (Fin (n+1)) ℂ

structure Aligned (L : Row E S N) (f : Fin (2*N+1) → S → ℕ)
    (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) where
  R : ℕ → Matrix (Fin (2*N+1)) (Fin (2*N+1)) E
  det : ∀ k, (R k).det ≠ 0
  flag : ∀ k s, Adapted (fun m => L (s,m)) (fun i => f i s) (R k)
  bound : ∀ᶠ k in atTop, ∀ v,
    (∀ x, cost v (B v) (change (R k) (det k) x) ≤ 4 * fieldSq v x) ∧
    (∀ x, fieldSq v ((change (R k) (det k)).symm x) ≤ 4 * cost v (B v) x)
  vol : ∀ (v : InfinitePlace E) (q : Fin (2*N+1) → ℕ) m,
    Tendsto (fun k => logVol (fun i : {i // m ≤ q i} =>
      evaluate v (normEquiv (B v) (hb v)) (R k i.val))) atTop (𝓝 0)

theorem aligned (h : InPlace L f) (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) :
    Nonempty (Aligned L f B hb) := by
  obtain ⟨A,ha,hs⟩ := h
  let W := fun v => normEquiv (B v) (hb v)
  choose b hba using fun v => evaluated_basis v (W v) A ha
  obtain ⟨R,u,hr,ho,ht⟩ := near_rows A ha (fun v => evaluate v (W v))
    (fun v => evaluate_smul v (W v)) b hba
  have hd (k : ℕ) : (R k).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    exact (hr k (fun _ => 0) monotone_const 0).2.comp
      (fun i => ⟨i,le_rfl⟩) (fun _ _ h => congrArg Subtype.val h)
  refine ⟨⟨R,hd,?_,?_,?_⟩⟩
  · intro k s
    rw [funext (hs s).2]
    exact hr k _ (hs s).1
  · refine eventually_all.mpr fun v => ?_
    have hp : 0 < (1:ℝ)/(2*Fintype.card (Fin (2*N+1))) := by positivity
    have hu := eventually_all.mpr fun i => Metric.tendsto_nhds.mp (ht v i) _ hp
    filter_upwards [hu] with k hk
    exact change_bound v _ (hb v) _ (hd k) _ (ho v)
      (fun i => by simpa only [dist_eq_norm] using (hk i).le)
  · intro v q m
    exact gram_limit _ ((ho v).comp (fun i : {i // m ≤ q i} => i.val) Subtype.val_injective)
      _ (fun i => ht v i.val)

end
end Erdos137.Scalar.Frame
