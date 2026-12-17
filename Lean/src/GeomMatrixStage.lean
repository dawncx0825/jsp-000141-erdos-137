import GeomCoupledBatch

/-! Empirical concentration and the two-state comparison on a
common batch. The stage error is in the original cold price only. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A K X : Type} [Field A] [Field K] [NumberField K] [Fintype X]
  {T : Trial A ν X} {i : K →+* A} {S : Gauss.System i} {w : ν → ℝ} {t q : ℝ}

structure MatrixShift [Finite ν] (S : Gauss.System i) (T : Trial A ν X) (w : ν → ℝ) (t q : ℝ)
    (v : InfinitePlace K) where
  D : Coupled T
  w₁ : Option ν → ℝ
  w₂ : ν → ℝ
  M : (K →+* ℂ) → ℝ
  radius : (K →+* ℂ) → Option ν → ℝ
  Z : ℝ
  arch : D.Arch i radius M Z
  C : Body S.cold.lab X
  sim : C.out.Sim S.cold.lab.int (D.gears.mapCoeff (S.arena.eval w₁))
  radii : t • radius v.embedding = w₁ - fill w + q • fill (w₂ - w)

variable [Nonempty X] [Finite ν] [Costs] [IsTotallyComplex K]
  [CharZero A] [Algebra.IsAlgebraic ℚ A]

def MatrixShift.stagePrice {v : InfinitePlace K} (g : MatrixShift S T w t q v)
    (R : Rows X) (r ε : ℝ) :=
  let c := T.stage S.arena R r S.cold w - ε
  t*((1+ε)*g.M v.embedding+T.dim+ε*g.Z) +
    (((Coupled.cover S.cold T g.C).backed R r).ord - r*R.base-c) +
    q*(T.stage S.arena R r S.cold g.w₂-c)

set_option maxHeartbeats 1500000 in
theorem matrix_stage (hS : Core S) (R : Rows X)
    (W : Finset (FinPlace K)) (ht : 0 < t) (hq : 0 ≤ q)
    (g : ∀ v : InfinitePlace K, MatrixShift S T w t q v)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop,
      (∑ v ∈ W, v.place.weight * S.mean v t (fun ω =>
        T.stage S.arena R r S.cold w - ε - T.stage S.arena R r (S.lab ω) w)) ≤
      𝔼 σ : K →+* ℂ, (g (InfinitePlace.mk σ)).stagePrice R r ε := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold w) ε he] with r hr
  obtain ⟨n,s,hn,hs,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  let G (v : InfinitePlace K) : Shift i (T.batchTape R r s).total w t q :=
    ⟨v.embedding, ((g v).D.batch R r s).total, (g v).D.batch_spec R r s,
      (g v).w₁,(g v).w₂,_,(g v).radius,
      (g v).D.batch_arch R r (g v).arch he htyp, (g v).radii⟩
  have hp := twoState hS (T.batchTape R r s).lay _ (T.batchTape_ne R r hs)
    (T.batchTape_int R r s) W ht hq G (fun _ => rfl)
  refine le_of_mul_le_mul_left (le_trans ?_ (hp.trans ?_)) (Nat.cast_pos.mpr hn)
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm,← Mean.mul]
    refine mul_le_mul_of_nonneg_left (Mean.mono _
      (((Mean.Bdd.const _).sub (hS.bounded_stage T R r v t w)).smul n)
      ((Mean.Bdd.const _).sub (hS.bounded_poly (P:=(T.batchTape R r s).total)
        (T.batchTape R r s).lay v t w)) ?_) v.place.weight_pos.le
    intro ω
    rw [← T.batchTape_ord,← T.batchTape_ord]
    unfold Trial.stage
    linarith only [hcold,Costs.ord_batch_le (T.body S.arena (S.lab ω) w) R r hs]
  · rw [mul_expect]
    refine expect_le_expect fun σ _ => ?_
    let v := InfinitePlace.mk σ
    have h₁ := ((g v).D.batch_le R r S.arena S.cold (g v).w₁ hS.cold_good
      (g v).C (g v).sim hs).trans
      (Costs.ord_batch_le (Coupled.cover S.cold T (g v).C) R r hs)
    have h₂ := Costs.ord_batch_le (T.body S.arena S.cold (g v).w₂) R r hs
    simp only [Shift.price,G,MatrixShift.stagePrice,Trial.stage,
      ← Trial.batchTape_ord]
    unfold v at h₁ h₂
    linarith only [hcold,h₁,mul_le_mul_of_nonneg_left h₂ hq,
      mul_le_mul_of_nonneg_left hcold hq]

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.matrix_stage
